# Reproduction Summary: *When renewal memory changes the logical correction*

## 1. Exact Theoretical Results (Sections 1–2 & Technical Details)

| Result | Quantity | Exact Rational Value | Decimal / Interval |
| :--- | :--- | :--- | :--- |
| **Proposition 1 & Witness (Fig. 1)** | Common 2-round moments $(M, C_1)$ | $(1/9, -1/27)$ | $(0.111111, -0.037037)$ |
| **Lag-2 separation** | Cross-check correlation $C_2$ (Law A vs. Law B) | $5/81$ vs. $23/243$ | $0.061728$ vs. $0.094650$ |
| **Opposite optimal recovery** | $P(X_1X_2X_3 \mid y=000000, A)$ vs. $P(I \mid y=000000, B)$ | $29/45$ vs. $1024/1755$ | $0.644444$ vs. $0.583476$ |
| **Corollary 1** | Minimax excess logical risk floor ($22{,}112$ shots at $5\%$) | $3809/469476$ | $0.8113$ pp |
| **Theorem 1 (Table 3)** | Refractory 2-round risk ($p=1/3, h=(1/4,1/3,2/5)$) | Renewal $3/8$ vs. i.i.d. $5/12$ | Excess risk $1/24$ ($4.17$ pp) |
| **Proposition 2 & Theorem 2** | Noisy readout ($q_L=1/20, q_R=1/10$) certified margin $G_y$ | A: $-494141/29160000$, B: $8124157/787320000$ | A: $[-24.11, -2.92]\times 10^{-3}$, B: $[0.53, 28.97]\times 10^{-3}$ |

---

## 2. Matched Four-Arm Surface-Code Replay (`shared_x`, 5,120 Circuits)

| Distance | Renewal | HMM | Renewal off | HMM off | Renewal Temporal Gain (pp) | HMM Temporal Gain (pp) | Matched HMM $-$ Renewal (pp) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$d=7$** ($2{,}560$ shots) | 9.41% (241) | 9.41% (241) | 11.68% (299) | 11.72% (300) | +2.27 [+0.49, +4.05] | +2.30 [+0.58, +4.03] | +0.00 [-0.38, +0.38] |
| **$d=11$** ($2{,}560$ shots) | 6.72% (172) | 6.64% (170) | 11.80% (302) | 11.91% (305) | +5.08 [+3.04, +7.12] | +5.27 [+3.22, +7.32] | -0.08 [-0.42, +0.27] |

---

## 3. Public Distance-29 Repetition-Code Hardware Transfer (Zenodo `10.5281/zenodo.13273331`)

- **Out-of-sample detector forecasting (`sample_00` $\to$ `sample_01`, $229{,}376{,}000$ decisions)**:
  - Static Bernoulli log-loss: `0.196280` nats/detector
  - Lag-1 Bernoulli log-loss: `0.179728` nats/detector (`99.6%` of elapsed-age improvement)
  - Elapsed-age ($\text{gap}\le 16$) log-loss: `0.179660` nats/detector (paired improvement `0.016620 [0.016447, 0.016793]` nats)
- **Causal log-odds MWPM edge reweighting**:
  - Five-qubit ($4$-check) spatial restriction ($8{,}192$ shots): Static `20.40%` (`1671` errors) vs. Age-adjusted `20.43%` (`1674` errors); `226` shots rescued, `229` shots spoiled (`-0.04 [-0.72, +0.65]` pp).
  - Full distance-29 repetition code ($2{,}048$ shots): `0` static errors vs. `0` age-adjusted errors.
