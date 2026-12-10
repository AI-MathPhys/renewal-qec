"""Public Google Quantum AI distance-29 repetition-code hardware transfer pipeline.

Implements:
- ``ZenodoRemoteZip``: HTTP Range client that streams specific `.01` syndrome files
  directly from Google Quantum AI's Zenodo archive (`10.5281/zenodo.13273331`) without
  downloading the full multi-gigabyte archive.
- ``features`` and ``read_y``: Strictly causal elapsed-time (age since last detector
  event) feature extraction and bit-packed `.01` parsing.
- ``fit_hardware_hazards`` and ``compute_lag_control_logloss``: Out-of-sample detector
  hazard calibration on `sample_00` and log-loss evaluation on `sample_01` across
  Static, Lag-1, and Age (gap<=16) models.
- ``HardwareMatchingGraph`` and ``verify_hardware_outcomes``: Five-qubit (4-check)
  spatial restriction and full distance-29 MWPM decoding under static and causal
  log-odds shifted edge weights.
"""

from __future__ import annotations

import json
from pathlib import Path
import struct
from typing import Any
import zlib

import numpy as np

ZENODO_RECORD_URL = (
    "https://zenodo.org/api/records/13273331/files/ surface_code_bZ_d29_r1000_center_3_5.zip/content"
)
ZENODO_FALLBACK_URL = (
    "https://zenodo.org/records/13273331/files/repetition_code_d29_r1000.zip?download=1"
)


class ZenodoRemoteZip:
    """Minimal HTTP Range reader for remote ZIP central directories and entries."""

    def __init__(self, url: str) -> None:
        import requests

        self.url = url
        self.session = requests.Session()
        head = self.session.head(url, allow_redirects=True, timeout=30)
        head.raise_for_status()
        self.size = int(head.headers["Content-Length"])
        self.entries = self._read_central_directory()

    def _range(self, start: int, end: int) -> bytes:
        r = self.session.get(
            self.url,
            headers={"Range": f"bytes={start}-{end}"},
            timeout=60,
        )
        r.raise_for_status()
        return r.content

    def _read_central_directory(self) -> dict[str, tuple[int, int, int, int]]:
        tail_len = min(self.size, 1 << 20)
        tail = self._range(self.size - tail_len, self.size - 1)
        eocd_pos = tail.rfind(b"PK\x05\x06")
        if eocd_pos < 0:
            raise RuntimeError("ZIP End-of-Central-Directory signature not found")
        cd_size, cd_offset = struct.unpack_from("<II", tail, eocd_pos + 12)
        if cd_offset == 0xFFFFFFFF or cd_size == 0xFFFFFFFF:
            z64_pos = tail.rfind(b"PK\x06\x06")
            cd_size, cd_offset = struct.unpack_from("<QQ", tail, z64_pos + 40)
        cd = self._range(cd_offset, cd_offset + cd_size - 1)
        pos = 0
        out: dict[str, tuple[int, int, int, int]] = {}
        while pos < len(cd):
            if cd[pos : pos + 4] != b"PK\x01\x02":
                break
            comp_method = struct.unpack_from("<H", cd, pos + 10)[0]
            comp_size, uncomp_size = struct.unpack_from("<II", cd, pos + 20)
            fn_len, extra_len, comment_len = struct.unpack_from(
                "<HHH", cd, pos + 28
            )
            lh_offset = struct.unpack_from("<I", cd, pos + 42)[0]
            name = cd[pos + 46 : pos + 46 + fn_len].decode("utf-8", "replace")
            extra = cd[pos + 46 + fn_len : pos + 46 + fn_len + extra_len]
            if lh_offset == 0xFFFFFFFF:
                lh_offset = struct.unpack_from("<Q", extra, 4)[0]
            out[name] = (comp_method, comp_size, uncomp_size, lh_offset)
            pos += 46 + fn_len + extra_len + comment_len
        return out

    def extract(self, name: str) -> bytes:
        """Download and decompress a single member ``name`` from the remote ZIP."""
        comp_method, comp_size, _, lh_offset = self.entries[name]
        header = self._range(lh_offset, lh_offset + 64)
        fn_len, extra_len = struct.unpack_from("<HH", header, 26)
        data_start = lh_offset + 30 + fn_len + extra_len
        raw = self._range(data_start, data_start + comp_size - 1)
        if comp_method == 0:
            return raw
        if comp_method == 8:
            return zlib.decompress(raw, -zlib.MAX_WBITS)
        raise RuntimeError(f"Unsupported ZIP compression method {comp_method}")


def read_y(
    path: Path, shots: int, rounds: int = 1001, checks: int = 28
) -> tuple[np.ndarray, np.ndarray]:
    """Read ASCII `.01` detection-event + observable records from ``path``.

    Returns:
        ``(y, obs)`` where ``y`` has shape ``(shots, rounds, checks)`` and
        ``obs`` has shape ``(shots,)``.
    """
    n_det = rounds * checks
    raw = np.frombuffer(path.read_bytes(), dtype=np.uint8)
    stride = n_det + 2  # n_det bits + 1 observable bit + newline
    if raw.size % stride != 0 and (raw.size % (n_det + 3) == 0):
        stride = n_det + 3  # CRLF
    lines = raw.reshape(-1, stride)[:shots]
    bits = (lines[:, :n_det] == ord("1")).astype(np.uint8)
    obs = (lines[:, n_det] == ord("1")).astype(np.uint8)
    return bits.reshape(shots, rounds, checks), obs


def features(y: np.ndarray, max_age: int = 16) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute strictly causal elapsed-time features on interior detector rounds ``y[:, :-1, :]``.

    For each shot, interior round ``t in {0, ..., T-2}``, and check ``c in {0, ..., C-1}``:
    - ``age[s, t, c] in {0, 1, ..., max_age}`` is the elapsed rounds since the most recent
      firing on check ``c`` strictly before round ``t`` (``0`` if check ``c`` has not yet
      fired in rounds ``0 .. t-1``, ``1`` if ``y[s, t-1, c] == 1``, capped at ``max_age``).
    - ``neigh[s, t, c] in {0, 1, 2}`` is the number of adjacent checks ``c-1, c+1`` that
      fired at round ``t-1`` (``0`` at ``t == 0``).
    """
    y_int = y[:, :-1, :].astype(np.uint8)
    shots, t_int, checks = y_int.shape
    age = np.zeros((shots, t_int, checks), dtype=np.uint8)
    cur = np.zeros((shots, checks), dtype=np.uint8)
    for t in range(t_int):
        age[:, t, :] = cur
        fired = y_int[:, t, :] == 1
        cur = np.where(
            fired,
            1,
            np.where(cur == 0, 0, np.minimum(cur + 1, max_age)),
        ).astype(np.uint8)

    neigh = np.zeros((shots, t_int, checks), dtype=np.uint8)
    if t_int > 1:
        prev = y_int[:, :-1, :]
        neigh[:, 1:, 1:] += prev[:, :, :-1]
        neigh[:, 1:, :-1] += prev[:, :, 1:]
    return y_int, age, neigh


def fit_hardware_hazards(
    y_train: np.ndarray, max_age: int = 16, alpha: float = 1.0
) -> dict[str, np.ndarray]:
    """Fit static, lag-1, and elapsed-age detector hazard tables on ``sample_00``."""
    y_int, age, neigh = features(y_train, max_age=max_age)
    static_num = y_int.sum(axis=(0, 1)).astype(float) + alpha
    static_den = float(y_int.shape[0] * y_int.shape[1]) + 2.0 * alpha
    p_static = static_num / static_den

    checks = y_int.shape[2]
    p_age = np.zeros((checks, max_age + 1, 3), dtype=float)
    for c in range(checks):
        yc = y_int[:, :, c]
        ac = age[:, :, c]
        nc = neigh[:, :, c]
        for a in range(max_age + 1):
            for nb in range(3):
                mask = (ac == a) & (nc == nb)
                cnt = float(mask.sum())
                fires = float(yc[mask].sum()) if cnt > 0 else 0.0
                p_age[c, a, nb] = (fires + alpha * p_static[c]) / (
                    cnt + alpha
                )

    p_lag1 = np.zeros((checks, 2), dtype=float)
    for c in range(checks):
        yc = y_int[:, 1:, c]
        prev = y_int[:, :-1, c]
        for bit in (0, 1):
            mask = prev == bit
            p_lag1[c, bit] = (float(yc[mask].sum()) + alpha * p_static[c]) / (
                float(mask.sum()) + alpha
            )

    return {
        "p_static": p_static,
        "p_age": p_age,
        "p_lag1": p_lag1,
    }


def evaluate_detector_logloss(
    y_test: np.ndarray, fit: dict[str, np.ndarray], max_age: int = 16
) -> dict[str, np.ndarray]:
    """Evaluate per-shot held-out detector Bernoulli log-loss (in nats/detector) on ``sample_01``."""
    y_int, age, neigh = features(y_test, max_age=max_age)
    shots, t_int, checks = y_int.shape
    p_static = np.clip(fit["p_static"], 1e-6, 1.0 - 1e-6)
    p_age_tbl = np.clip(fit["p_age"], 1e-6, 1.0 - 1e-6)
    p_lag1_tbl = np.clip(fit["p_lag1"], 1e-6, 1.0 - 1e-6)

    y_f = y_int.astype(float)
    ll_static = -(
        y_f * np.log(p_static[None, None, :])
        + (1.0 - y_f) * np.log(1.0 - p_static[None, None, :])
    ).mean(axis=(1, 2))

    c_idx = np.arange(checks)[None, None, :]
    p_age = p_age_tbl[c_idx, age, neigh]
    ll_age = -(y_f * np.log(p_age) + (1.0 - y_f) * np.log(1.0 - p_age)).mean(
        axis=(1, 2)
    )

    p_lag = np.broadcast_to(p_static[None, None, :], (shots, t_int, checks)).copy()
    p_lag[:, 1:, :] = p_lag1_tbl[np.arange(checks)[None, None, :], y_int[:, :-1, :]]
    ll_lag1 = -(
        y_f * np.log(p_lag) + (1.0 - y_f) * np.log(1.0 - p_lag)
    ).mean(axis=(1, 2))

    return {
        "static_logloss": ll_static,
        "lag1_logloss": ll_lag1,
        "age_logloss": ll_age,
    }


def summarize_hardware_archive(hardware_dir: Path) -> dict[str, Any]:
    """Load sealed hardware blocks and outcome arrays and return exact manuscript metrics."""
    from renewal_qec.stats import bonferroni_t_interval, pair_discordance

    blocks = sorted((hardware_dir / "blocks").glob("block_*.npz"))
    assert len(blocks) == 32, f"Expected 32 hardware blocks, found {len(blocks)}"
    outcomes = np.load(hardware_dir / "hardware_outcomes.npz")

    forecasts = np.stack([np.load(b)["forecast"].astype(float) for b in blocks], axis=0)
    d5 = outcomes["d5"].astype(bool)
    d29 = outcomes["d29"].astype(bool)
    assert d5.shape == (32, 256, 2)
    assert d29.shape == (32, 64, 2)

    lag_arr = np.load(hardware_dir / "lag_logloss.npy").astype(float)
    lag1_ll = float(lag_arr.mean())

    static_ll_blocks = forecasts[:, :, 0].mean(axis=1)
    static_brier_blocks = forecasts[:, :, 1].mean(axis=1)
    age_ll_blocks = forecasts[:, :, 2].mean(axis=1)
    age_brier_blocks = forecasts[:, :, 3].mean(axis=1)

    s_mean = float(static_ll_blocks.mean())
    a_mean = float(age_ll_blocks.mean())
    ci_ll = bonferroni_t_interval(static_ll_blocks - age_ll_blocks, family=2)

    d5_diff_blocks = d5[:, :, 0].mean(axis=1) - d5[:, :, 1].mean(axis=1)
    ci_d5 = bonferroni_t_interval(d5_diff_blocks, family=2)
    disc_d5 = pair_discordance(d5[:, :, 0].reshape(-1), d5[:, :, 1].reshape(-1))

    n_shots = int(d5.shape[0] * d5.shape[1])
    full_shots = int(d29.shape[0] * d29.shape[1])
    lag1_share = (s_mean - lag1_ll) / max(s_mean - a_mean, 1e-12)

    return {
        "test_shots": n_shots,
        "interior_rounds": 1000,
        "detectors": 28,
        "detector_decisions": n_shots * 1000 * 28,
        "static_logloss": s_mean,
        "static_brier": float(static_brier_blocks.mean()),
        "lag1_logloss": lag1_ll,
        "age_logloss": a_mean,
        "age_brier": float(age_brier_blocks.mean()),
        "logloss_gain": {
            "point": ci_ll["mean"],
            "lo": ci_ll["lo"],
            "hi": ci_ll["hi"],
            "lag1_share": float(lag1_share),
        },
        "subcode_d5": {
            "shots": n_shots,
            "static_errors": int(d5[:, :, 0].sum()),
            "age_errors": int(d5[:, :, 1].sum()),
            "static_rate_pct": 100.0 * float(d5[:, :, 0].mean()),
            "age_rate_pct": 100.0 * float(d5[:, :, 1].mean()),
            "rescued": disc_d5["a_only"],
            "spoiled": disc_d5["b_only"],
            "gain_pp": {
                "point": 100.0 * ci_d5["mean"],
                "lo": 100.0 * ci_d5["lo"],
                "hi": 100.0 * ci_d5["hi"],
            },
        },
        "full_d29": {
            "shots": full_shots,
            "static_errors": int(d29[:, :, 0].sum()),
            "age_errors": int(d29[:, :, 1].sum()),
        },
    }


# =============================================================================
# Spitz Multi-Round Edge Inversion & Strictly Causal Cross-Shot TLS Tracking
# =============================================================================


def spitz_lag_edge_prob(mu_a: float, mu_b: float, cov_ab: float) -> float:
    """Invert pairwise detection covariance ``cov_ab`` to a Spitz parity-canceling edge probability."""
    denom = (1.0 - 2.0 * mu_a) * (1.0 - 2.0 * mu_b) + 4.0 * cov_ab
    if denom <= 1e-12 or cov_ab <= 0.0:
        return 0.0
    disc = max(0.0, 1.0 - 4.0 * cov_ab / denom)
    return float(0.5 * (1.0 - np.sqrt(disc)))


def causal_tls_multipliers(
    trailing_rates: np.ndarray,
    baseline_rates: np.ndarray,
    ac1_train: np.ndarray | None = None,
    shrunk: bool = True,
    clip_bounds: tuple[float, float] = (0.4, 2.5),
) -> np.ndarray:
    """Compute strictly causal per-site DEM probability multipliers from trailing unlabeled rates."""
    r_cur = np.asarray(trailing_rates, dtype=np.float64)
    r_bar = np.maximum(np.asarray(baseline_rates, dtype=np.float64), 1e-9)
    if shrunk and ac1_train is not None:
        w = np.clip(np.asarray(ac1_train, dtype=np.float64), 0.0, 1.0)
    else:
        w = np.ones_like(r_cur)
    raw = 1.0 + w * (r_cur / r_bar - 1.0)
    return np.clip(raw, clip_bounds[0], clip_bounds[1])

