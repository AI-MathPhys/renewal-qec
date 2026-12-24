"""Regression tests for the two-part release and measurement ordering."""
import io
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pytest

from renewal_qec import zenodo

ROOT = Path(__file__).resolve().parents[1]


def test_hardware_selection():
    records = json.loads((ROOT / "configs/hardware_inputs.json").read_text(encoding="utf-8"))
    members = json.loads((ROOT / "configs/google_members.json").read_text(encoding="utf-8"))
    assert len(records["records"]) == 6
    assert len(members) == 236
    archives = {f["key"] for rec in records["records"] for f in rec["files"]}
    assert {r["archive"] for r in members.values()} == {a for a in archives if a.endswith(".zip")}
    circuits = {Path(n).parent for n in members if n.endswith("circuit_ideal.stim")}
    assert len(circuits) == 35
    assert all((d / "detection_events.b8").as_posix() in members for d in circuits)
    assert all((d / "obs_flips_actual.b8").as_posix() in members for d in circuits
               if not d.name.startswith("sample_"))


def test_measurement_order(monkeypatch):
    pytest.importorskip("h5py")
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    from convert_rigetti import ordered
    arrays = {"3": np.array([[1, 2], [3, 4]]), "7": np.array([[5], [6]])}
    assert ordered(arrays, ["3", "7", "3"]).tolist() == [[1, 5, 2], [3, 6, 4]]
    with pytest.raises(ValueError):
        ordered(arrays, ["3", "7"])


def test_download_prefers_main_zip(tmp_path, monkeypatch):
    keys = ["renewal-qec-hardware-v2.0.0.zip", "renewal-qec-data-v2.0.0.zip"]
    meta = {"files": [{"key": key, "links": {"self": key}} for key in keys]}

    def retrieve(key, target):
        with ZipFile(target, "w") as archive:
            archive.writestr("data/key.txt", key)

    monkeypatch.setattr(zenodo.urllib.request, "urlopen",
                        lambda *args, **kwargs: io.BytesIO(json.dumps(meta).encode()))
    monkeypatch.setattr(zenodo.urllib.request, "urlretrieve", retrieve)
    zenodo.download_zenodo_archive("test", tmp_path)
    assert (tmp_path / keys[1]).exists()
    with pytest.raises(FileNotFoundError):
        zenodo.download_zenodo_archive("test", tmp_path, filename="absent.zip")
