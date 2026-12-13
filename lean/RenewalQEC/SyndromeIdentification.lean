import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import RenewalQEC.MathlibExt.RenewalProcess
import RenewalQEC.MathlibExt.BayesDecision
import RenewalQEC.ThreeRoundWitness

/-!
# Syndrome-Based Identification, Readout Cancellation, and Physical Admissibility

This file formalizes **Propositions S1 & S2** (`prop:identification`, `prop:noisy_readout`,
Main Eqs. (5)–(6), Eq. (S29), SI Sections B.1–B.2), the **three-round renewal admissibility cone**
(SI Section B.3, Eq. (S30)), and the **Spitz parity-inversion identity** (SI Section E.3) from
*Temporal fault memory and the limits of local noise calibration in quantum error correction*.

## Main results

1. **Proposition S1 (`prop_identification` & `prop_identification_unique`, Main Eqs. (5)–(6),
   SI Section B.1)**:
   For three independent stationary renewal qubits (`0 < p < 1/2`), the ideal overlapping-check
   parity moments satisfy `M = (1 - 2p)²` and `C_k = M (1 - 4p + 4p r_k)` (`1 ≤ k < T`), invert
   uniquely via `p = (1 - √M) / 2` and `r_k = (C_k / M - 1 + 4p) / (4p)`, and uniquely determine
   the full `T`-round 3-qubit fault distribution, all joint syndrome–class masses, and the
   Bayes-optimal recovery on every non-tied record. Also evaluates the exact Witness A/B lag-2
   moments `5/81` vs `23/243` (separation `8/243`, midpoint `19/243`).
2. **Proposition S2 (`prop_noisy_readout_cancellation` & `prop_noisy_readout_unique`, Eq. (S29),
   SI Section B.2)**:
   With unknown independent raw readout flip rates `q_L, q_R ∈ [0, 1/2)` on the two checks,
   interior noisy check-change parity moments satisfy `M_j = m² a_j`, `C_0 = m² a_L a_R`, and
   `C_k = C_0 (1 - 4p + 4p r_k)` with `m = 1 - 2p` and `a_j = (1 - 2q_j)² > 0`. The exact ratios
   recover `m² = M_L M_R / C_0`, `p`, `r_k` (`1 ≤ k < T`), `q_L`, and `q_R` simultaneously.
3. **Three-round renewal admissibility (SI Section B.3, Eq. (S30))**:
   Exact necessary and sufficient characterization (`admissible_three_round_iff`) of when
   `(p, r₁, r₂)` extends to a `WaitingTimeLaw` with `rate = p`; equivalence for `0 < p < 1/2`
   between extendibility, the renewal cone Eq. (S30), and nonnegativity of all eight three-round
   word probabilities together with `P(100) > 0` (`admissible_three_round_cone_iff`); plus the
   explicit counterexample `(p, r₁, r₂) = (1/10, 0, 1)` (`non_admissible_counterexample`).
4. **Spitz parity-inversion identity (`spitz_parity_inversion`, SI Section E.3)**:
   Microscopic 3-Bernoulli XOR detector model (`D_a = B_a ⊕ S`, `D_b = B_b ⊕ S`) deriving the
   marginal firing rates `μ_a, μ_b`, covariance `c_ab`, and exact inversion formula for `p_ab`.
-/

open scoped BigOperators

namespace RenewalQEC

/-! ### 1. Parity sign and single-site / three-qubit expectation toolkit -/

/-- Parity sign `(-1)^b ∈ {-1, +1}` of a Boolean fault or check indicator. -/
def paritySign (b : Bool) : ℝ := if b then -1 else 1

lemma paritySign_xor (a b : Bool) : paritySign (xor a b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [paritySign]

lemma paritySign_sq (a : Bool) : paritySign a * paritySign a = 1 := by
  cases a <;> norm_num [paritySign]

lemma paritySign_eq_linear (a : Bool) :
    paritySign a = 1 - 2 * (if a = true then (1 : ℝ) else 0) := by
  cases a <;> norm_num [paritySign]

lemma paritySign_mul_eq_linear (a b : Bool) :
    paritySign a * paritySign b =
      1 - 2 * (if a = true then (1 : ℝ) else 0) - 2 * (if b = true then (1 : ℝ) else 0) +
        4 * (if a = true ∧ b = true then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> norm_num [paritySign]

/-- Single-site parity expectation `E[(-1)^{Z_t}] = 1 - 2p` under the inclusion–exclusion law. -/
theorem sum_wordProb_paritySign {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (t : Fin T) :
    ∑ z : Fin T → Bool, wordProb p r z * paritySign (z t) = 1 - 2 * p := by
  have hlin : ∀ z : Fin T → Bool,
      wordProb p r z * paritySign (z t) =
        wordProb p r z - 2 * (if z t = true then wordProb p r z else 0) := by
    intro z
    rw [paritySign_eq_linear]
    cases z t <;> simp
    ring
  simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  rw [sum_wordProb, sum_wordProb_at_round]

/-- Single-site two-time parity correlation `E[(-1)^{Z_{t₁} + Z_{t₂}}] = 1 - 4p + 4p r_{t₂ - t₁}`. -/
theorem sum_wordProb_paritySign_pair {T : ℕ} (p : ℝ) (r : ℕ → ℝ)
    {t₁ t₂ : Fin T} (hlt : t₁ < t₂) :
    ∑ z : Fin T → Bool, wordProb p r z * (paritySign (z t₁) * paritySign (z t₂)) =
      1 - 4 * p + 4 * p * r (t₂.val - t₁.val) := by
  have hlin : ∀ z : Fin T → Bool,
      wordProb p r z * (paritySign (z t₁) * paritySign (z t₂)) =
        wordProb p r z -
        2 * (if z t₁ = true then wordProb p r z else 0) -
        2 * (if z t₂ = true then wordProb p r z else 0) +
        4 * (if z t₁ = true ∧ z t₂ = true then wordProb p r z else 0) := by
    intro z
    rw [paritySign_mul_eq_linear]
    cases z t₁ <;> cases z t₂ <;> simp <;> ring
  simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]
  rw [sum_wordProb, sum_wordProb_at_round, sum_wordProb_at_round, sum_wordProb_at_pair p r hlt]
  ring

/-- Three-qubit factorization (Fubini) over `Z : Fin 3 → Fin T → Bool`. -/
lemma sum_fin3_prod {T : ℕ} (f : Fin 3 → (Fin T → Bool) → ℝ) :
    ∑ Z : Fin 3 → Fin T → Bool, (∏ i : Fin 3, f i (Z i)) =
      (∑ z : Fin T → Bool, f 0 z) * (∑ z : Fin T → Bool, f 1 z) * (∑ z : Fin T → Bool, f 2 z) := by
  have h := (Fintype.prod_sum f).symm
  rw [Fin.prod_univ_three] at h
  exact h

/-! ### 2. Proposition S1 (`prop:identification`, Main Eqs. (5)–(6), SI Section B.1) -/

/-- Left overlapping check sign `(-1)^{D_{12,t}} = (-1)^{Z_{0,t} ⊕ Z_{1,t}}`. -/
def idealCheckSignL {T : ℕ} (Z : Fin 3 → Fin T → Bool) (t : Fin T) : ℝ :=
  paritySign (xor (Z 0 t) (Z 1 t))

/-- Right overlapping check sign `(-1)^{D_{23,t}} = (-1)^{Z_{1,t} ⊕ Z_{2,t}}`. -/
def idealCheckSignR {T : ℕ} (Z : Fin 3 → Fin T → Bool) (t : Fin T) : ℝ :=
  paritySign (xor (Z 1 t) (Z 2 t))

/-- Ideal single-check parity expectation `M = E[(-1)^{D_{12,t}}]` (Main Eq. (5)). -/
def idealSingleCheckMoment {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (t : Fin T) : ℝ :=
  ∑ Z : Fin 3 → Fin T → Bool, multiWordProb p r Z * idealCheckSignL Z t

/-- Ideal overlapping cross-check parity expectation `C_{t₂ - t₁} = E[(-1)^{D_{12,t₁} + D_{23,t₂}}]`
(Main Eq. (5)). -/
def idealCrossCheckMoment {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (t₁ t₂ : Fin T) : ℝ :=
  ∑ Z : Fin 3 → Fin T → Bool,
    multiWordProb p r Z * (idealCheckSignL Z t₁ * idealCheckSignR Z t₂)

theorem idealSingleCheckMoment_eq {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (t : Fin T) :
    idealSingleCheckMoment p r t = (1 - 2 * p) ^ 2 := by
  unfold idealSingleCheckMoment multiWordProb idealCheckSignL
  have hterm : ∀ Z : Fin 3 → Fin T → Bool,
      (∏ i : Fin 3, wordProb p r (Z i)) * paritySign (xor (Z 0 t) (Z 1 t)) =
        ∏ i : Fin 3,
          (if i = 0 then wordProb p r (Z i) * paritySign (Z i t)
           else if i = 1 then wordProb p r (Z i) * paritySign (Z i t)
           else wordProb p r (Z i)) := by
    intro Z
    rw [Fin.prod_univ_three, Fin.prod_univ_three, paritySign_xor]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  simp_rw [hterm]
  rw [sum_fin3_prod (fun i z =>
    if i = 0 then wordProb p r z * paritySign (z t)
    else if i = 1 then wordProb p r z * paritySign (z t)
    else wordProb p r z)]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
  rw [sum_wordProb_paritySign, sum_wordProb]
  ring

theorem idealCrossCheckMoment_eq_zero {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (t : Fin T) :
    idealCrossCheckMoment p r t t = (1 - 2 * p) ^ 2 := by
  unfold idealCrossCheckMoment multiWordProb idealCheckSignL idealCheckSignR
  have hterm : ∀ Z : Fin 3 → Fin T → Bool,
      (∏ i : Fin 3, wordProb p r (Z i)) *
          (paritySign (xor (Z 0 t) (Z 1 t)) * paritySign (xor (Z 1 t) (Z 2 t))) =
        ∏ i : Fin 3,
          (if i = 0 then wordProb p r (Z i) * paritySign (Z i t)
           else if i = 1 then wordProb p r (Z i)
           else wordProb p r (Z i) * paritySign (Z i t)) := by
    intro Z
    rw [Fin.prod_univ_three, Fin.prod_univ_three, paritySign_xor, paritySign_xor]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    have hsq := paritySign_sq (Z 1 t)
    calc wordProb p r (Z 0) * wordProb p r (Z 1) * wordProb p r (Z 2) *
          (paritySign (Z 0 t) * paritySign (Z 1 t) * (paritySign (Z 1 t) * paritySign (Z 2 t)))
        = wordProb p r (Z 0) * paritySign (Z 0 t) * wordProb p r (Z 1) *
            (wordProb p r (Z 2) * paritySign (Z 2 t)) * (paritySign (Z 1 t) * paritySign (Z 1 t)) := by ring
      _ = wordProb p r (Z 0) * paritySign (Z 0 t) * wordProb p r (Z 1) *
            (wordProb p r (Z 2) * paritySign (Z 2 t)) := by rw [hsq, mul_one]
  simp_rw [hterm]
  rw [sum_fin3_prod (fun i z =>
    if i = 0 then wordProb p r z * paritySign (z t)
    else if i = 1 then wordProb p r z
    else wordProb p r z * paritySign (z t))]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
  rw [sum_wordProb_paritySign, sum_wordProb]
  ring

theorem idealCrossCheckMoment_eq_pos {T : ℕ} (p : ℝ) (r : ℕ → ℝ)
    {t₁ t₂ : Fin T} (hlt : t₁ < t₂) :
    idealCrossCheckMoment p r t₁ t₂ =
      (1 - 2 * p) ^ 2 * (1 - 4 * p + 4 * p * r (t₂.val - t₁.val)) := by
  unfold idealCrossCheckMoment multiWordProb idealCheckSignL idealCheckSignR
  have hterm : ∀ Z : Fin 3 → Fin T → Bool,
      (∏ i : Fin 3, wordProb p r (Z i)) *
          (paritySign (xor (Z 0 t₁) (Z 1 t₁)) * paritySign (xor (Z 1 t₂) (Z 2 t₂))) =
        ∏ i : Fin 3,
          (if i = 0 then wordProb p r (Z i) * paritySign (Z i t₁)
           else if i = 1 then wordProb p r (Z i) * (paritySign (Z i t₁) * paritySign (Z i t₂))
           else wordProb p r (Z i) * paritySign (Z i t₂)) := by
    intro Z
    rw [Fin.prod_univ_three, Fin.prod_univ_three, paritySign_xor, paritySign_xor]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  simp_rw [hterm]
  rw [sum_fin3_prod (fun i z =>
    if i = 0 then wordProb p r z * paritySign (z t₁)
    else if i = 1 then wordProb p r z * (paritySign (z t₁) * paritySign (z t₂))
    else wordProb p r z * paritySign (z t₂))]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
  rw [sum_wordProb_paritySign, sum_wordProb_paritySign, sum_wordProb_paritySign_pair p r hlt]
  ring

/-- **Proposition S1 (`prop:identification`, Main Eqs. (5)–(6), SI Section B.1)**:
For `0 < p < 1/2`, the ideal overlapping-check moments `(M, C_1, …, C_{T-1})` invert uniquely to
`(p, r_1, …, r_{T-1})`, which uniquely determine the full `T`-round three-qubit joint distribution,
all joint syndrome–class masses `rep3JointMass`, and the risk/Bayes-optimality of every decoder. -/
theorem prop_identification {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (r : ℕ → ℝ) :
    let t0 : Fin T := ⟨0, by omega⟩
    let M := idealSingleCheckMoment p r t0
    M = (1 - 2 * p) ^ 2 ∧
    p = (1 - Real.sqrt M) / 2 ∧
    (∀ k : ℕ, 1 ≤ k → ∀ hkT : k < T,
      let Ck := idealCrossCheckMoment p r t0 ⟨k, hkT⟩
      Ck = M * (1 - 4 * p + 4 * p * r k) ∧
      r k = (Ck / M - 1 + 4 * p) / (4 * p)) := by
  dsimp only
  let t0 : Fin T := ⟨0, by omega⟩
  have hM : idealSingleCheckMoment p r t0 = (1 - 2 * p) ^ 2 :=
    idealSingleCheckMoment_eq p r t0
  have h12p : 0 < 1 - 2 * p := by linarith
  have hMpos : 0 < (1 - 2 * p) ^ 2 := sq_pos_of_pos h12p
  refine ⟨hM, ?_, ?_⟩
  · rw [hM, Real.sqrt_sq (le_of_lt h12p)]; ring
  · intro k hk1 hkT
    have hlt : t0 < ⟨k, hkT⟩ := by
      change 0 < k; omega
    have hCk := idealCrossCheckMoment_eq_pos p r hlt
    simp only [t0, Nat.sub_zero] at hCk
    rw [← hM] at hCk
    refine ⟨hCk, ?_⟩
    have hMne : idealSingleCheckMoment p r t0 ≠ 0 := by rw [hM]; exact ne_of_gt hMpos
    have h4p : 4 * p ≠ 0 := by linarith
    rw [hCk, mul_div_cancel_left₀ _ hMne]
    field_simp [h4p]
    ring

/-- **Uniqueness corollary of Proposition S1**: if two stationary renewal parameter sets
`(p₁, r₁)` and `(p₂, r₂)` with `p₁, p₂ ∈ (0, 1/2)` produce the same ideal moments `M` and
`C_k` (`1 ≤ k < T`), then they agree on `p` and all lags `1 ≤ k < T`, hence induce the exact
same `T`-round three-qubit trajectory distribution, the exact same joint syndrome–class masses,
and identical risks / Bayes-optimal recoveries on every non-tied record. -/
theorem prop_identification_unique {T : ℕ} (hT : 1 ≤ T)
    {p₁ p₂ : ℝ} (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1 / 2) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1 / 2)
    (r₁ r₂ : ℕ → ℝ)
    (hM_eq : idealSingleCheckMoment p₁ r₁ (⟨0, by omega⟩ : Fin T) =
             idealSingleCheckMoment p₂ r₂ (⟨0, by omega⟩ : Fin T))
    (hC_eq : ∀ k : ℕ, 1 ≤ k → ∀ hkT : k < T,
      idealCrossCheckMoment p₁ r₁ (⟨0, by omega⟩ : Fin T) ⟨k, hkT⟩ =
      idealCrossCheckMoment p₂ r₂ (⟨0, by omega⟩ : Fin T) ⟨k, hkT⟩) :
    p₁ = p₂ ∧
    (∀ k, 1 ≤ k → k < T → r₁ k = r₂ k) ∧
    (∀ Z : Fin 3 → Fin T → Bool, multiWordProb p₁ r₁ Z = multiWordProb p₂ r₂ Z) ∧
    (∀ (y : Fin T → Fin 2 → Bool) (ℓ : Bool),
      rep3JointMass p₁ r₁ y ℓ = rep3JointMass p₂ r₂ y ℓ) ∧
    (∀ δ : RandomizedDecoder (Fin T → Fin 2 → Bool) Bool,
      risk (rep3JointMass (T := T) p₁ r₁) δ = risk (rep3JointMass (T := T) p₂ r₂) δ) ∧
    bayesRisk (rep3JointMass (T := T) p₁ r₁) = bayesRisk (rep3JointMass (T := T) p₂ r₂) := by
  have id1 := prop_identification hT hp₁0 hp₁1 r₁
  have id2 := prop_identification hT hp₂0 hp₂1 r₂
  have hp_eq : p₁ = p₂ := by rw [id1.2.1, hM_eq, ← id2.2.1]
  have hr_eq : ∀ k, 1 ≤ k → k < T → r₁ k = r₂ k := by
    intro k hk1 hkT
    rw [(id1.2.2 k hk1 hkT).2, (id2.2.2 k hk1 hkT).2, hM_eq, hC_eq k hk1 hkT, hp_eq]
  have hmulti : ∀ Z : Fin 3 → Fin T → Bool, multiWordProb p₁ r₁ Z = multiWordProb p₂ r₂ Z := by
    intro Z
    unfold multiWordProb
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hp_eq]
    exact wordProb_congr_lags p₂ hr_eq (Z i)
  have hjoint : ∀ (y : Fin T → Fin 2 → Bool) (ℓ : Bool),
      rep3JointMass p₁ r₁ y ℓ = rep3JointMass p₂ r₂ y ℓ := by
    intro y ℓ
    unfold rep3JointMass
    exact Finset.sum_congr rfl fun Z _ => hmulti Z
  have hjoint_fn : rep3JointMass (T := T) p₁ r₁ = rep3JointMass (T := T) p₂ r₂ := by
    funext y ℓ; exact hjoint y ℓ
  exact ⟨hp_eq, hr_eq, hmulti, hjoint, fun δ => by rw [hjoint_fn], by rw [hjoint_fn]⟩

/-- Exact lag-2 overlapping-check moments for Witness Laws A and B (SI Section B.1):
`M = 1/9`, `C_2(A) = 5/81`, `C_2(B) = 23/243`, separation `Δ = 8/243`, midpoint `19/243`. -/
theorem witnessLaws_lag2_moments :
    idealSingleCheckMoment witnessLawA.rate (returnProb witnessLawA.pmf) (0 : Fin 3) = 1 / 9 ∧
    idealCrossCheckMoment witnessLawA.rate (returnProb witnessLawA.pmf) (0 : Fin 3) (2 : Fin 3) =
      5 / 81 ∧
    idealCrossCheckMoment witnessLawB.rate (returnProb witnessLawB.pmf) (0 : Fin 3) (2 : Fin 3) =
      23 / 243 ∧
    (23 / 243 : ℝ) - 5 / 81 = 8 / 243 ∧
    ((5 / 81 : ℝ) + 23 / 243) / 2 = 19 / 243 := by
  have hA_rate : witnessLawA.rate = 1 / 3 := witnessLawA_params.1
  have hB_rate : witnessLawB.rate = 1 / 3 := witnessLawB_params.1
  have hA_r2 : returnProb witnessLawA.pmf 2 = 2 / 3 := witnessLawA_params.2.2
  have hB_r2 : returnProb witnessLawB.pmf 2 = 8 / 9 := witnessLawB_params.2.2
  have hlt : (0 : Fin 3) < (2 : Fin 3) := by decide
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [idealSingleCheckMoment_eq, hA_rate]; norm_num
  · rw [idealCrossCheckMoment_eq_pos _ _ hlt, hA_rate]
    change (1 - 2 * (1 / 3)) ^ 2 * (1 - 4 * (1 / 3) + 4 * (1 / 3) * returnProb witnessLawA.pmf 2) = 5 / 81
    rw [hA_r2]; norm_num
  · rw [idealCrossCheckMoment_eq_pos _ _ hlt, hB_rate]
    change (1 - 2 * (1 / 3)) ^ 2 * (1 - 4 * (1 / 3) + 4 * (1 / 3) * returnProb witnessLawB.pmf 2) = 23 / 243
    rw [hB_r2]; norm_num

/-! ### 3. Proposition S2 (`prop:noisy_readout`, Eq. (S29), SI Section B.2) -/

/-- Independent Bernoulli readout-flip probability of a `(T + 1)`-round raw measurement error word
`e : Fin (T + 1) → Bool` at flip rate `q`. -/
def bernoulliWordProb {T : ℕ} (q : ℝ) (e : Fin (T + 1) → Bool) : ℝ :=
  ∏ s : Fin (T + 1), if e s then q else 1 - q

lemma sum_bernoulliWordProb_factor {T : ℕ} (q : ℝ) (g : Fin (T + 1) → Bool → ℝ) :
    ∑ e : Fin (T + 1) → Bool, (∏ s : Fin (T + 1), (if e s then q else 1 - q) * g s (e s)) =
      ∏ s : Fin (T + 1), (q * g s true + (1 - q) * g s false) := by
  rw [← Fintype.prod_sum (fun s b => (if b = true then q else 1 - q) * g s b)]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

lemma sum_bernoulliWordProb {T : ℕ} (q : ℝ) :
    ∑ e : Fin (T + 1) → Bool, bernoulliWordProb q e = 1 := by
  have h := sum_bernoulliWordProb_factor (T := T) q (fun _ _ => 1)
  simp only [mul_one, add_sub_cancel, Finset.prod_const_one] at h
  exact h

/-- Adjacent raw readout-flip attenuation `E[(-1)^{E_{t} ⊕ E_{t+1}}] = (1 - 2q)²` (SI Section B.2). -/
lemma sum_bernoulliWordProb_adj_xor {T : ℕ} (q : ℝ) (t : Fin T) :
    ∑ e : Fin (T + 1) → Bool,
      bernoulliWordProb q e * paritySign (xor (e t.castSucc) (e t.succ)) = (1 - 2 * q) ^ 2 := by
  have hne : t.castSucc ≠ t.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  let g : Fin (T + 1) → Bool → ℝ :=
    fun s b => if s = t.castSucc ∨ s = t.succ then paritySign b else 1
  have hterm : ∀ e : Fin (T + 1) → Bool,
      bernoulliWordProb q e * paritySign (xor (e t.castSucc) (e t.succ)) =
        ∏ s : Fin (T + 1), (if e s then q else 1 - q) * g s (e s) := by
    intro e
    unfold bernoulliWordProb
    rw [Finset.prod_mul_distrib, paritySign_xor]
    congr 1
    have hprod_g : ∏ s : Fin (T + 1), g s (e s) =
        ∏ s ∈ ({t.castSucc, t.succ} : Finset (Fin (T + 1))), g s (e s) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun s _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [g, hnot.1, hnot.2]
    rw [hprod_g, Finset.prod_pair hne]
    simp [g]
  simp_rw [hterm]
  rw [sum_bernoulliWordProb_factor]
  have hprod_rhs : ∏ s : Fin (T + 1), (q * g s true + (1 - q) * g s false) =
      ∏ s ∈ ({t.castSucc, t.succ} : Finset (Fin (T + 1))), (q * g s true + (1 - q) * g s false) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun s _ hnot => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [g, hnot.1, hnot.2, or_self, ↓reduceIte]
    ring
  rw [hprod_rhs, Finset.prod_pair hne]
  simp only [g, true_or, or_true, ↓reduceIte, paritySign, Bool.false_eq_true]
  ring

/-- Noisy interior left check-change sign `U_{L,t} = (-1)^{D_{12,t} ⊕ E_{L,t} ⊕ E_{L,t+1}}`. -/
def noisyCheckSignL {T : ℕ} (Z : Fin 3 → Fin T → Bool) (eL : Fin (T + 1) → Bool) (t : Fin T) : ℝ :=
  idealCheckSignL Z t * paritySign (xor (eL t.castSucc) (eL t.succ))

/-- Noisy interior right check-change sign `U_{R,t} = (-1)^{D_{23,t} ⊕ E_{R,t} ⊕ E_{R,t+1}}`. -/
def noisyCheckSignR {T : ℕ} (Z : Fin 3 → Fin T → Bool) (eR : Fin (T + 1) → Bool) (t : Fin T) : ℝ :=
  idealCheckSignR Z t * paritySign (xor (eR t.castSucc) (eR t.succ))

/-- Noisy population moment `M_L = E[U_{L,t}]`. -/
def noisyMomentL {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (qL qR : ℝ) (t : Fin T) : ℝ :=
  ∑ Z : Fin 3 → Fin T → Bool, ∑ eL : Fin (T + 1) → Bool, ∑ eR : Fin (T + 1) → Bool,
    multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
      noisyCheckSignL Z eL t

/-- Noisy population moment `M_R = E[U_{R,t}]`. -/
def noisyMomentR {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (qL qR : ℝ) (t : Fin T) : ℝ :=
  ∑ Z : Fin 3 → Fin T → Bool, ∑ eL : Fin (T + 1) → Bool, ∑ eR : Fin (T + 1) → Bool,
    multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
      noisyCheckSignR Z eR t

/-- Noisy population cross-check moment `C_k = E[U_{L,t₁} U_{R,t₂}]`. -/
def noisyCrossMoment {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (qL qR : ℝ) (t₁ t₂ : Fin T) : ℝ :=
  ∑ Z : Fin 3 → Fin T → Bool, ∑ eL : Fin (T + 1) → Bool, ∑ eR : Fin (T + 1) → Bool,
    multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
      (noisyCheckSignL Z eL t₁ * noisyCheckSignR Z eR t₂)

lemma noisyMomentL_eq {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (qL qR : ℝ) (t : Fin T) :
    noisyMomentL p r qL qR t = (1 - 2 * p) ^ 2 * (1 - 2 * qL) ^ 2 := by
  unfold noisyMomentL noisyCheckSignL
  have h1 : ∀ Z : Fin 3 → Fin T → Bool,
      (∑ eL : Fin (T + 1) → Bool, ∑ eR : Fin (T + 1) → Bool,
        multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
          (idealCheckSignL Z t * paritySign (xor (eL t.castSucc) (eL t.succ)))) =
      (multiWordProb p r Z * idealCheckSignL Z t) * (1 - 2 * qL) ^ 2 := by
    intro Z
    have hinner : ∀ eL : Fin (T + 1) → Bool,
        (∑ eR : Fin (T + 1) → Bool,
          multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
            (idealCheckSignL Z t * paritySign (xor (eL t.castSucc) (eL t.succ)))) =
        (multiWordProb p r Z * idealCheckSignL Z t) *
          (bernoulliWordProb qL eL * paritySign (xor (eL t.castSucc) (eL t.succ))) := by
      intro eL
      have hfac : ∀ eR : Fin (T + 1) → Bool,
          multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
            (idealCheckSignL Z t * paritySign (xor (eL t.castSucc) (eL t.succ))) =
          ((multiWordProb p r Z * idealCheckSignL Z t) *
            (bernoulliWordProb qL eL * paritySign (xor (eL t.castSucc) (eL t.succ)))) *
            bernoulliWordProb qR eR := fun eR => by ring
      simp_rw [hfac, ← Finset.mul_sum, sum_bernoulliWordProb, mul_one]
    simp_rw [hinner, ← Finset.mul_sum, sum_bernoulliWordProb_adj_xor]
  simp_rw [h1, ← Finset.sum_mul]
  exact congrArg (· * (1 - 2 * qL) ^ 2) (idealSingleCheckMoment_eq p r t)

lemma noisyMomentR_eq {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (qL qR : ℝ) (t : Fin T) :
    noisyMomentR p r qL qR t = (1 - 2 * p) ^ 2 * (1 - 2 * qR) ^ 2 := by
  unfold noisyMomentR noisyCheckSignR
  have hR_ideal : ∑ Z : Fin 3 → Fin T → Bool, multiWordProb p r Z * idealCheckSignR Z t =
      (1 - 2 * p) ^ 2 := by
    unfold multiWordProb idealCheckSignR
    have hterm : ∀ Z : Fin 3 → Fin T → Bool,
        (∏ i : Fin 3, wordProb p r (Z i)) * paritySign (xor (Z 1 t) (Z 2 t)) =
          ∏ i : Fin 3,
            (if i = 0 then wordProb p r (Z i)
             else if i = 1 then wordProb p r (Z i) * paritySign (Z i t)
             else wordProb p r (Z i) * paritySign (Z i t)) := by
      intro Z
      rw [Fin.prod_univ_three, Fin.prod_univ_three, paritySign_xor]
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
      ring
    simp_rw [hterm]
    rw [sum_fin3_prod (fun i z =>
      if i = 0 then wordProb p r z
      else if i = 1 then wordProb p r z * paritySign (z t)
      else wordProb p r z * paritySign (z t))]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    rw [sum_wordProb, sum_wordProb_paritySign]
    ring
  have h1 : ∀ Z : Fin 3 → Fin T → Bool,
      (∑ eL : Fin (T + 1) → Bool, ∑ eR : Fin (T + 1) → Bool,
        multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
          (idealCheckSignR Z t * paritySign (xor (eR t.castSucc) (eR t.succ)))) =
      (multiWordProb p r Z * idealCheckSignR Z t) * (1 - 2 * qR) ^ 2 := by
    intro Z
    have hinner : ∀ eL : Fin (T + 1) → Bool,
        (∑ eR : Fin (T + 1) → Bool,
          multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
            (idealCheckSignR Z t * paritySign (xor (eR t.castSucc) (eR t.succ)))) =
        (multiWordProb p r Z * idealCheckSignR Z t) * bernoulliWordProb qL eL * (1 - 2 * qR) ^ 2 := by
      intro eL
      have hfac : ∀ eR : Fin (T + 1) → Bool,
          multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
            (idealCheckSignR Z t * paritySign (xor (eR t.castSucc) (eR t.succ))) =
          ((multiWordProb p r Z * idealCheckSignR Z t) * bernoulliWordProb qL eL) *
            (bernoulliWordProb qR eR * paritySign (xor (eR t.castSucc) (eR t.succ))) := fun eR => by ring
      simp_rw [hfac, ← Finset.mul_sum, sum_bernoulliWordProb_adj_xor]
    simp_rw [hinner]
    have hfac2 : ∀ eL : Fin (T + 1) → Bool,
        (multiWordProb p r Z * idealCheckSignR Z t) * bernoulliWordProb qL eL * (1 - 2 * qR) ^ 2 =
        ((multiWordProb p r Z * idealCheckSignR Z t) * (1 - 2 * qR) ^ 2) * bernoulliWordProb qL eL :=
      fun eL => by ring
    simp_rw [hfac2, ← Finset.mul_sum, sum_bernoulliWordProb, mul_one]
  simp_rw [h1, ← Finset.sum_mul]
  rw [hR_ideal]

lemma noisyCrossMoment_factor {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (qL qR : ℝ) (t₁ t₂ : Fin T) :
    noisyCrossMoment p r qL qR t₁ t₂ =
      idealCrossCheckMoment p r t₁ t₂ * (1 - 2 * qL) ^ 2 * (1 - 2 * qR) ^ 2 := by
  unfold noisyCrossMoment noisyCheckSignL noisyCheckSignR idealCrossCheckMoment
  have h1 : ∀ Z : Fin 3 → Fin T → Bool,
      (∑ eL : Fin (T + 1) → Bool, ∑ eR : Fin (T + 1) → Bool,
        multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
          (idealCheckSignL Z t₁ * paritySign (xor (eL t₁.castSucc) (eL t₁.succ)) *
            (idealCheckSignR Z t₂ * paritySign (xor (eR t₂.castSucc) (eR t₂.succ))))) =
      (multiWordProb p r Z * (idealCheckSignL Z t₁ * idealCheckSignR Z t₂)) *
        (1 - 2 * qL) ^ 2 * (1 - 2 * qR) ^ 2 := by
    intro Z
    have hinner : ∀ eL : Fin (T + 1) → Bool,
        (∑ eR : Fin (T + 1) → Bool,
          multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
            (idealCheckSignL Z t₁ * paritySign (xor (eL t₁.castSucc) (eL t₁.succ)) *
              (idealCheckSignR Z t₂ * paritySign (xor (eR t₂.castSucc) (eR t₂.succ))))) =
        ((multiWordProb p r Z * (idealCheckSignL Z t₁ * idealCheckSignR Z t₂)) * (1 - 2 * qR) ^ 2) *
          (bernoulliWordProb qL eL * paritySign (xor (eL t₁.castSucc) (eL t₁.succ))) := by
      intro eL
      have hfac : ∀ eR : Fin (T + 1) → Bool,
          multiWordProb p r Z * bernoulliWordProb qL eL * bernoulliWordProb qR eR *
            (idealCheckSignL Z t₁ * paritySign (xor (eL t₁.castSucc) (eL t₁.succ)) *
              (idealCheckSignR Z t₂ * paritySign (xor (eR t₂.castSucc) (eR t₂.succ)))) =
          ((multiWordProb p r Z * (idealCheckSignL Z t₁ * idealCheckSignR Z t₂)) *
            (bernoulliWordProb qL eL * paritySign (xor (eL t₁.castSucc) (eL t₁.succ)))) *
            (bernoulliWordProb qR eR * paritySign (xor (eR t₂.castSucc) (eR t₂.succ))) := fun eR => by ring
      simp_rw [hfac, ← Finset.mul_sum, sum_bernoulliWordProb_adj_xor]
      ring
    simp_rw [hinner, ← Finset.mul_sum, sum_bernoulliWordProb_adj_xor]
    ring
  simp_rw [h1]
  have hpull : ∀ Z : Fin 3 → Fin T → Bool,
      multiWordProb p r Z * (idealCheckSignL Z t₁ * idealCheckSignR Z t₂) *
          (1 - 2 * qL) ^ 2 * (1 - 2 * qR) ^ 2 =
      (multiWordProb p r Z * (idealCheckSignL Z t₁ * idealCheckSignR Z t₂)) *
        ((1 - 2 * qL) ^ 2 * (1 - 2 * qR) ^ 2) := fun Z => by ring
  simp_rw [hpull, ← Finset.sum_mul]
  ring

/-- **Proposition S2 (`prop:noisy_readout`, Eq. (S29), SI Section B.2 — Exact cancellation of
unknown readout error rates)**:
For `0 < p < 1/2` and unknown independent per-check readout flip rates `q_L, q_R ∈ [0, 1/2)`,
the noisy interior check-change parity moments `(M_L, M_R, C_0, C_1, …, C_{T-1})` satisfy
`M_j = m² a_j`, `C_0 = m² a_L a_R > 0`, `C_k = C_0 (1 - 4p + 4p r_k)`, and invert uniquely to
`(m², p, r_1, …, r_{T-1}, q_L, q_R)` via Eq. (S29). -/
theorem prop_noisy_readout_cancellation {T : ℕ} (hT : 1 ≤ T)
    {p qL qR : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hqL1 : qL < 1 / 2) (hqR1 : qR < 1 / 2)
    (r : ℕ → ℝ) :
    let t0 : Fin T := ⟨0, by omega⟩
    let ML := noisyMomentL p r qL qR t0
    let MR := noisyMomentR p r qL qR t0
    let C0 := noisyCrossMoment p r qL qR t0 t0
    let mSq := ML * MR / C0
    0 < C0 ∧
    mSq = (1 - 2 * p) ^ 2 ∧
    p = (1 - Real.sqrt mSq) / 2 ∧
    qL = (1 - Real.sqrt (ML / mSq)) / 2 ∧
    qR = (1 - Real.sqrt (MR / mSq)) / 2 ∧
    (∀ k : ℕ, 1 ≤ k → ∀ hkT : k < T,
      let Ck := noisyCrossMoment p r qL qR t0 ⟨k, hkT⟩
      Ck = C0 * (1 - 4 * p + 4 * p * r k) ∧
      r k = (Ck / C0 - 1 + 4 * p) / (4 * p)) := by
  dsimp only
  let t0 : Fin T := ⟨0, by omega⟩
  have h12p : 0 < 1 - 2 * p := by linarith
  have h12qL : 0 < 1 - 2 * qL := by linarith
  have h12qR : 0 < 1 - 2 * qR := by linarith
  have hML : noisyMomentL p r qL qR t0 = (1 - 2 * p) ^ 2 * (1 - 2 * qL) ^ 2 :=
    noisyMomentL_eq p r qL qR t0
  have hMR : noisyMomentR p r qL qR t0 = (1 - 2 * p) ^ 2 * (1 - 2 * qR) ^ 2 :=
    noisyMomentR_eq p r qL qR t0
  have hC0 : noisyCrossMoment p r qL qR t0 t0 =
      (1 - 2 * p) ^ 2 * (1 - 2 * qL) ^ 2 * (1 - 2 * qR) ^ 2 := by
    rw [noisyCrossMoment_factor, idealCrossCheckMoment_eq_zero]
  have hC0_pos : 0 < noisyCrossMoment p r qL qR t0 t0 := by
    rw [hC0]; positivity
  have hm2_pos : 0 < (1 - 2 * p) ^ 2 := sq_pos_of_pos h12p
  have hmSq : noisyMomentL p r qL qR t0 * noisyMomentR p r qL qR t0 /
      noisyCrossMoment p r qL qR t0 t0 = (1 - 2 * p) ^ 2 := by
    rw [hML, hMR, hC0]
    have hne : (1 - 2 * p) ^ 2 * (1 - 2 * qL) ^ 2 * (1 - 2 * qR) ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hne]; ring
  refine ⟨hC0_pos, hmSq, ?_, ?_, ?_, ?_⟩
  · rw [hmSq, Real.sqrt_sq (le_of_lt h12p)]; ring
  · rw [hmSq, hML, mul_div_cancel_left₀ _ (ne_of_gt hm2_pos), Real.sqrt_sq (le_of_lt h12qL)]; ring
  · rw [hmSq, hMR, mul_div_cancel_left₀ _ (ne_of_gt hm2_pos), Real.sqrt_sq (le_of_lt h12qR)]; ring
  · intro k hk1 hkT
    have hlt : t0 < ⟨k, hkT⟩ := by change 0 < k; omega
    have hCk : noisyCrossMoment p r qL qR t0 ⟨k, hkT⟩ =
        noisyCrossMoment p r qL qR t0 t0 * (1 - 4 * p + 4 * p * r k) := by
      rw [noisyCrossMoment_factor, idealCrossCheckMoment_eq_pos p r hlt, hC0]
      simp only [t0, Nat.sub_zero]
      ring
    refine ⟨hCk, ?_⟩
    have h4p : 4 * p ≠ 0 := by linarith
    rw [hCk, mul_div_cancel_left₀ _ (ne_of_gt hC0_pos)]
    field_simp [h4p]
    ring

/-- **Joint identifiability uniqueness corollary of Proposition S2**: if two parameter tuples
`(p₁, r₁, qL₁, qR₁)` and `(p₂, r₂, qL₂, qR₂)` in `(0, 1/2) × ℝ^ℕ × (-∞, 1/2)^2` produce the same
noisy interior moments `(M_L, M_R, C_0, C_1, …, C_{T-1})`, then they agree on `p`, `q_L`, `q_R`,
and all lags `r_k` (`1 ≤ k < T`). -/
theorem prop_noisy_readout_unique {T : ℕ} (hT : 1 ≤ T)
    {p₁ p₂ qL₁ qL₂ qR₁ qR₂ : ℝ}
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1 / 2) (hqL₁ : qL₁ < 1 / 2) (hqR₁ : qR₁ < 1 / 2)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1 / 2) (hqL₂ : qL₂ < 1 / 2) (hqR₂ : qR₂ < 1 / 2)
    (r₁ r₂ : ℕ → ℝ)
    (hML : noisyMomentL p₁ r₁ qL₁ qR₁ (⟨0, by omega⟩ : Fin T) =
           noisyMomentL p₂ r₂ qL₂ qR₂ (⟨0, by omega⟩ : Fin T))
    (hMR : noisyMomentR p₁ r₁ qL₁ qR₁ (⟨0, by omega⟩ : Fin T) =
           noisyMomentR p₂ r₂ qL₂ qR₂ (⟨0, by omega⟩ : Fin T))
    (hC0 : noisyCrossMoment p₁ r₁ qL₁ qR₁ (⟨0, by omega⟩ : Fin T) (⟨0, by omega⟩ : Fin T) =
           noisyCrossMoment p₂ r₂ qL₂ qR₂ (⟨0, by omega⟩ : Fin T) (⟨0, by omega⟩ : Fin T))
    (hCk : ∀ k : ℕ, 1 ≤ k → ∀ hkT : k < T,
      noisyCrossMoment p₁ r₁ qL₁ qR₁ (⟨0, by omega⟩ : Fin T) ⟨k, hkT⟩ =
      noisyCrossMoment p₂ r₂ qL₂ qR₂ (⟨0, by omega⟩ : Fin T) ⟨k, hkT⟩) :
    p₁ = p₂ ∧ qL₁ = qL₂ ∧ qR₁ = qR₂ ∧ ∀ k, 1 ≤ k → k < T → r₁ k = r₂ k := by
  have id1 := prop_noisy_readout_cancellation hT hp₁0 hp₁1 hqL₁ hqR₁ r₁
  have id2 := prop_noisy_readout_cancellation hT hp₂0 hp₂1 hqL₂ hqR₂ r₂
  have hp_eq : p₁ = p₂ := by rw [id1.2.2.1, hML, hMR, hC0, ← id2.2.2.1]
  have hqL_eq : qL₁ = qL₂ := by rw [id1.2.2.2.1, hML, hMR, hC0, ← id2.2.2.2.1]
  have hqR_eq : qR₁ = qR₂ := by rw [id1.2.2.2.2.1, hML, hMR, hC0, ← id2.2.2.2.2.1]
  refine ⟨hp_eq, hqL_eq, hqR_eq, fun k hk1 hkT => ?_⟩
  rw [(id1.2.2.2.2.2 k hk1 hkT).2, (id2.2.2.2.2.2 k hk1 hkT).2, hCk k hk1 hkT, hC0, hp_eq]

/-! ### 4. Physical admissibility of three-round renewal parameters (SI Section B.3, Eq. (S30)) -/

/-- **Exact three-round waiting-time extendibility criterion (SI Section B.3)**:
For `p ∈ (0, 1)` and `r₁, r₂ ∈ ℝ`, writing `f₁ = r₁`, `f₂ = r₂ - r₁²`, `τ = 1 - f₁ - f₂`,
there exists a `WaitingTimeLaw` with `rate = p`, `returnProb 1 = r₁`, `returnProb 2 = r₂`
if and only if `f₁ ≥ 0, f₂ ≥ 0, τ ≥ 0`, and either `(τ > 0 ∧ 3 - 2 f₁ - f₂ ≤ 1 / p)` or
`(τ = 0 ∧ 1 / p = f₁ + 2 f₂)`. -/
theorem admissible_three_round_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r₁ r₂ : ℝ) :
    let f₁ := r₁
    let f₂ := r₂ - r₁ ^ 2
    let τ := 1 - f₁ - f₂
    (∃ L : WaitingTimeLaw, L.rate = p ∧ returnProb L.pmf 1 = r₁ ∧ returnProb L.pmf 2 = r₂) ↔
      (0 ≤ f₁ ∧ 0 ≤ f₂ ∧ 0 ≤ τ ∧
        ((0 < τ ∧ 3 - 2 * f₁ - f₂ ≤ 1 / p) ∨ (τ = 0 ∧ 1 / p = f₁ + 2 * f₂))) := by
  dsimp only
  set f₁ := r₁
  set f₂ := r₂ - r₁ ^ 2
  set τ := 1 - f₁ - f₂
  constructor
  · -- Necessity
    rintro ⟨L, hrate, hr1, hr2⟩
    have hpmf1 : L.pmf 1 = f₁ := by rw [← returnProb_one L.pmf, hr1]
    have hpmf2 : L.pmf 2 = f₂ := by rw [pmf_two_eq_returnProb_sub_sq L.pmf, hr1, hr2]
    have hf1_nn : 0 ≤ f₁ := hpmf1 ▸ L.pmf_nonneg 1
    have hf2_nn : 0 ≤ f₂ := hpmf2 ▸ L.pmf_nonneg 2
    have hmean_eq : L.mean = 1 / p := by
      have hmean_pos : 0 < L.mean := by
        by_contra hle
        push Not at hle
        have hnn : 0 ≤ L.mean := tsum_nonneg fun w => mul_nonneg (Nat.cast_nonneg w) (L.pmf_nonneg w)
        have h0 : L.mean = 0 := le_antisymm hle hnn
        rw [WaitingTimeLaw.rate, h0, div_zero] at hrate
        linarith
      rw [WaitingTimeLaw.rate] at hrate
      calc L.mean = 1 / (1 / L.mean) := (one_div_one_div _).symm
        _ = 1 / p := by rw [hrate]
    -- Split `∑' w, L.pmf w = 1` at `w ∈ {0, 1, 2}` vs `w ≥ 3`.
    have hsum_split : ∑' w : ℕ, L.pmf w =
        L.pmf 0 + L.pmf 1 + L.pmf 2 + ∑' w : ℕ, (if 3 ≤ w then L.pmf w else 0) := by
      have hfin : Summable (fun w : ℕ => if w < 3 then L.pmf w else 0) :=
        summable_of_ne_finset_zero (s := {0, 1, 2}) fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          rw [if_neg (by omega)]
      have htail : Summable (fun w : ℕ => if 3 ≤ w then L.pmf w else 0) := by
        refine L.pmf_summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact L.pmf_nonneg w; exact le_rfl])
          (fun w => by split_ifs <;> [exact le_rfl; exact L.pmf_nonneg w])
      have hrew : L.pmf = fun w => (if w < 3 then L.pmf w else 0) + (if 3 ≤ w then L.pmf w else 0) := by
        funext w; by_cases h : w < 3 <;> simp [h, show ¬(3 ≤ w) ↔ w < 3 by omega]
      conv_lhs => rw [hrew]
      rw [hfin.tsum_add htail]
      have h3 : ∑' w : ℕ, (if w < 3 then L.pmf w else 0) = L.pmf 0 + L.pmf 1 + L.pmf 2 := by
        rw [tsum_eq_sum (s := {0, 1, 2})]
        · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [Nat.reduceLT, ↓reduceIte]; ring
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          rw [if_neg (by omega)]
      rw [h3]
    have hτ_eq : ∑' w : ℕ, (if 3 ≤ w then L.pmf w else 0) = τ := by
      rw [L.tsum_pmf, L.pmf_zero, hpmf1, hpmf2] at hsum_split
      dsimp only [τ]; linarith
    have hτ_nn : 0 ≤ τ := by
      rw [← hτ_eq]
      exact tsum_nonneg fun w => by split_ifs <;> [exact L.pmf_nonneg w; exact le_rfl]
    -- Split `L.mean = ∑' w, w * L.pmf w` at `w ∈ {0, 1, 2}` vs `w ≥ 3`.
    have hmean_split : L.mean =
        f₁ + 2 * f₂ + ∑' w : ℕ, (if 3 ≤ w then (w : ℝ) * L.pmf w else 0) := by
      have hfin : Summable (fun w : ℕ => if w < 3 then (w : ℝ) * L.pmf w else 0) :=
        summable_of_ne_finset_zero (s := {0, 1, 2}) fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          rw [if_neg (by omega)]
      have htail : Summable (fun w : ℕ => if 3 ≤ w then (w : ℝ) * L.pmf w else 0) := by
        refine L.mean_summable.of_nonneg_of_le
          (fun w => by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg w) (L.pmf_nonneg w); exact le_rfl])
          (fun w => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg w) (L.pmf_nonneg w)])
      unfold WaitingTimeLaw.mean
      have hrew : (fun w : ℕ => (w : ℝ) * L.pmf w) =
          fun w : ℕ => (if w < 3 then (w : ℝ) * L.pmf w else 0) + (if 3 ≤ w then (w : ℝ) * L.pmf w else 0) := by
        funext w; by_cases h : w < 3 <;> simp [h, show ¬(3 ≤ w) ↔ w < 3 by omega]
      rw [hrew, hfin.tsum_add htail]
      have h3 : ∑' w : ℕ, (if w < 3 then (w : ℝ) * L.pmf w else 0) = f₁ + 2 * f₂ := by
        rw [tsum_eq_sum (s := {0, 1, 2})]
        · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [Nat.reduceLT, ↓reduceIte, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul,
            Nat.cast_ofNat, hpmf1, hpmf2]; ring
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          rw [if_neg (by omega)]
      rw [h3]
    refine ⟨hf1_nn, hf2_nn, hτ_nn, ?_⟩
    rcases lt_or_eq_of_le hτ_nn with hτpos | hτ0
    · left
      refine ⟨hτpos, ?_⟩
      have htail_pmf : Summable (fun w : ℕ => if 3 ≤ w then L.pmf w else 0) := by
        refine L.pmf_summable.of_nonneg_of_le
          (fun w => by split_ifs <;> [exact L.pmf_nonneg w; exact le_rfl])
          (fun w => by split_ifs <;> [exact le_rfl; exact L.pmf_nonneg w])
      have htail_mean : Summable (fun w : ℕ => if 3 ≤ w then (w : ℝ) * L.pmf w else 0) := by
        refine L.mean_summable.of_nonneg_of_le
          (fun w => by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg w) (L.pmf_nonneg w); exact le_rfl])
          (fun w => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg w) (L.pmf_nonneg w)])
      have hge3 : 3 * τ ≤ ∑' w : ℕ, (if 3 ≤ w then (w : ℝ) * L.pmf w else 0) := by
        rw [← hτ_eq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun w => ?_) (htail_pmf.mul_left 3) htail_mean
        by_cases hw : 3 ≤ w
        · rw [if_pos hw, if_pos hw]
          have h3w : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
          exact mul_le_mul_of_nonneg_right h3w (L.pmf_nonneg w)
        · rw [if_neg hw, if_neg hw, mul_zero]
      dsimp only [τ] at hge3
      linarith
    · right
      have hτ_zero : τ = 0 := hτ0.symm
      refine ⟨hτ_zero, ?_⟩
      have htail_pmf : Summable (fun w : ℕ => if 3 ≤ w then L.pmf w else 0) := by
        refine L.pmf_summable.of_nonneg_of_le
          (fun w => by split_ifs <;> [exact L.pmf_nonneg w; exact le_rfl])
          (fun w => by split_ifs <;> [exact le_rfl; exact L.pmf_nonneg w])
      have hpmf_zero_ge3 : ∀ w, 3 ≤ w → L.pmf w = 0 := by
        intro w hw
        have hle : (if 3 ≤ w then L.pmf w else 0) ≤ ∑' k : ℕ, (if 3 ≤ k then L.pmf k else 0) :=
          htail_pmf.le_tsum w (fun k _ => by split_ifs <;> [exact L.pmf_nonneg k; exact le_rfl])
        rw [if_pos hw, hτ_eq, hτ_zero] at hle
        exact le_antisymm hle (L.pmf_nonneg w)
      have htail_zero : ∑' w : ℕ, (if 3 ≤ w then (w : ℝ) * L.pmf w else 0) = 0 := by
        have hfn : (fun w : ℕ => if 3 ≤ w then (w : ℝ) * L.pmf w else 0) = fun _ => 0 := by
          funext w; by_cases hw : 3 ≤ w <;> simp [hw, hpmf_zero_ge3]
        rw [hfn, tsum_zero]
      rw [htail_zero, add_zero] at hmean_split
      linarith
  · -- Sufficiency
    rintro ⟨hf1_nn, hf2_nn, hτ_nn, (⟨hτpos, hineq⟩ | ⟨hτ0, hmean_eq⟩)⟩
    · -- `τ > 0`: place mass `f₁` at `1`, `f₂` at `2`, and `twoPointPMF τ M` at `⌊M⌋, ⌊M⌋ + 1` with `M ≥ 3`.
      let M : ℝ := (1 / p - f₁ - 2 * f₂) / τ
      have hM_ge3 : (3 : ℝ) ≤ M := by
        dsimp only [M]
        rw [le_div_iff₀ hτpos]
        dsimp only [τ]; linarith
      have hfloor_ge3 : 3 ≤ Nat.floor M := Nat.le_floor (by exact_mod_cast hM_ge3)
      have hM_nn : 0 ≤ M := by linarith
      have hs1 : Summable (fun w : ℕ => if w = 1 then f₁ else 0) :=
        summable_of_ne_finset_zero (s := {1}) fun w hw => by simp [Finset.mem_singleton.not.mp hw]
      have hs2 : Summable (fun w : ℕ => if w = 2 then f₂ else 0) :=
        summable_of_ne_finset_zero (s := {2}) fun w hw => by simp [Finset.mem_singleton.not.mp hw]
      have hm1 : Summable (fun w : ℕ => (w : ℝ) * (if w = 1 then f₁ else 0)) :=
        summable_of_ne_finset_zero (s := {1}) fun w hw => by simp [Finset.mem_singleton.not.mp hw]
      have hm2 : Summable (fun w : ℕ => (w : ℝ) * (if w = 2 then f₂ else 0)) :=
        summable_of_ne_finset_zero (s := {2}) fun w hw => by simp [Finset.mem_singleton.not.mp hw]
      let L : WaitingTimeLaw :=
        { pmf := fun w => (if w = 1 then f₁ else 0) + (if w = 2 then f₂ else 0) + twoPointPMF τ M w
          pmf_zero := by
            simp [twoPointPMF_eq_zero_of_lt (by omega : 0 < Nat.floor M)]
          pmf_nonneg := fun w =>
            add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
              (twoPointPMF_nonneg (le_of_lt hτpos) hM_nn w)
          pmf_summable := (hs1.add hs2).add (twoPointPMF_summable τ M)
          tsum_pmf := by
            rw [(hs1.add hs2).tsum_add (twoPointPMF_summable τ M), hs1.tsum_add hs2,
              tsum_ite_eq, tsum_ite_eq, twoPointPMF_tsum]
            dsimp only [τ]; ring
          mean_summable := by
            have hrew : (fun w : ℕ => (w : ℝ) * ((if w = 1 then f₁ else 0) +
                (if w = 2 then f₂ else 0) + twoPointPMF τ M w)) =
                fun w : ℕ => ((w : ℝ) * (if w = 1 then f₁ else 0) +
                  (w : ℝ) * (if w = 2 then f₂ else 0)) + (w : ℝ) * twoPointPMF τ M w := by
              funext w; ring
            rw [hrew]
            exact (hm1.add hm2).add (twoPointPMF_mean_summable τ M) }
      have hL1 : L.pmf 1 = f₁ := by
        simp [L, twoPointPMF_eq_zero_of_lt (by omega : 1 < Nat.floor M)]
      have hL2 : L.pmf 2 = f₂ := by
        simp [L, twoPointPMF_eq_zero_of_lt (by omega : 2 < Nat.floor M)]
      have hLmean : L.mean = 1 / p := by
        unfold WaitingTimeLaw.mean
        dsimp only [L]
        have hrew : (fun w : ℕ => (w : ℝ) * ((if w = 1 then f₁ else 0) +
            (if w = 2 then f₂ else 0) + twoPointPMF τ M w)) =
            fun w : ℕ => ((w : ℝ) * (if w = 1 then f₁ else 0) +
              (w : ℝ) * (if w = 2 then f₂ else 0)) + (w : ℝ) * twoPointPMF τ M w := by
          funext w; ring
        rw [hrew, (hm1.add hm2).tsum_add (twoPointPMF_mean_summable τ M), hm1.tsum_add hm2,
          twoPointPMF_tsum_mean]
        have h1sum : ∑' w : ℕ, (w : ℝ) * (if w = 1 then f₁ else 0) = f₁ := by
          rw [tsum_eq_sum (s := {1})]
          · simp
          · intro w hw; simp [Finset.mem_singleton.not.mp hw]
        have h2sum : ∑' w : ℕ, (w : ℝ) * (if w = 2 then f₂ else 0) = 2 * f₂ := by
          rw [tsum_eq_sum (s := {2})]
          · simp
          · intro w hw; simp [Finset.mem_singleton.not.mp hw]
        rw [h1sum, h2sum]
        dsimp only [M]
        rw [mul_div_cancel₀ _ (ne_of_gt hτpos)]
        ring
      refine ⟨L, ?_, ?_, ?_⟩
      · rw [WaitingTimeLaw.rate, hLmean, one_div_one_div]
      · rw [returnProb_one, hL1]
      · rw [returnProb_two, hL1, hL2]; dsimp only [f₁, f₂]; ring
    · -- `τ = 0`: supported strictly on `{1, 2}` with weights `f₁, f₂`.
      have hs1 : Summable (fun w : ℕ => if w = 1 then f₁ else 0) :=
        summable_of_ne_finset_zero (s := {1}) fun w hw => by simp [Finset.mem_singleton.not.mp hw]
      have hs2 : Summable (fun w : ℕ => if w = 2 then f₂ else 0) :=
        summable_of_ne_finset_zero (s := {2}) fun w hw => by simp [Finset.mem_singleton.not.mp hw]
      have hm1 : Summable (fun w : ℕ => (w : ℝ) * (if w = 1 then f₁ else 0)) :=
        summable_of_ne_finset_zero (s := {1}) fun w hw => by simp [Finset.mem_singleton.not.mp hw]
      have hm2 : Summable (fun w : ℕ => (w : ℝ) * (if w = 2 then f₂ else 0)) :=
        summable_of_ne_finset_zero (s := {2}) fun w hw => by simp [Finset.mem_singleton.not.mp hw]
      let L : WaitingTimeLaw :=
        { pmf := fun w => (if w = 1 then f₁ else 0) + (if w = 2 then f₂ else 0)
          pmf_zero := by simp
          pmf_nonneg := fun w => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
          pmf_summable := hs1.add hs2
          tsum_pmf := by
            rw [hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq]
            dsimp only [τ] at hτ0; linarith
          mean_summable := by
            have hrew : (fun w : ℕ => (w : ℝ) * ((if w = 1 then f₁ else 0) + (if w = 2 then f₂ else 0))) =
                fun w : ℕ => (w : ℝ) * (if w = 1 then f₁ else 0) + (w : ℝ) * (if w = 2 then f₂ else 0) := by
              funext w; ring
            rw [hrew]; exact hm1.add hm2 }
      have hL1 : L.pmf 1 = f₁ := by simp [L]
      have hL2 : L.pmf 2 = f₂ := by simp [L]
      have hLmean : L.mean = 1 / p := by
        unfold WaitingTimeLaw.mean; dsimp only [L]
        have hrew : (fun w : ℕ => (w : ℝ) * ((if w = 1 then f₁ else 0) + (if w = 2 then f₂ else 0))) =
            fun w : ℕ => (w : ℝ) * (if w = 1 then f₁ else 0) + (w : ℝ) * (if w = 2 then f₂ else 0) := by
          funext w; ring
        rw [hrew, hm1.tsum_add hm2]
        have h1sum : ∑' w : ℕ, (w : ℝ) * (if w = 1 then f₁ else 0) = f₁ := by
          rw [tsum_eq_sum (s := {1})]
          · simp
          · intro w hw; simp [Finset.mem_singleton.not.mp hw]
        have h2sum : ∑' w : ℕ, (w : ℝ) * (if w = 2 then f₂ else 0) = 2 * f₂ := by
          rw [tsum_eq_sum (s := {2})]
          · simp
          · intro w hw; simp [Finset.mem_singleton.not.mp hw]
        rw [h1sum, h2sum]; linarith
      refine ⟨L, ?_, ?_, ?_⟩
      · rw [WaitingTimeLaw.rate, hLmean, one_div_one_div]
      · rw [returnProb_one, hL1]
      · rw [returnProb_two, hL1, hL2]; dsimp only [f₁, f₂]; ring

/-- **Renewal cone equivalence (SI Section B.3, Eq. (S30))**:
For `0 < p < 1/2`, the following three conditions on `(p, r₁, r₂)` are pairwise equivalent:
1. Extendibility to a stationary renewal waiting-time law `L` with `L.rate = p`;
2. The four renewal cone inequalities Eq. (S30): `r₁ ≥ 0`, `r₂ - r₁² ≥ 0`, `r₁ + (r₂ - r₁²) < 1`,
   `3 - 2 r₁ - (r₂ - r₁²) ≤ 1 / p`;
3. Nonnegativity of all eight three-round word probabilities `wordProb p r z ≥ 0` together with
   strict positivity `wordProb p r (1, 0, 0) > 0`. -/
theorem admissible_three_round_cone_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (r : ℕ → ℝ) :
    let r₁ := r 1
    let r₂ := r 2
    ((∃ L : WaitingTimeLaw, L.rate = p ∧ returnProb L.pmf 1 = r₁ ∧ returnProb L.pmf 2 = r₂) ↔
      (0 ≤ r₁ ∧ 0 ≤ r₂ - r₁ ^ 2 ∧ r₁ + (r₂ - r₁ ^ 2) < 1 ∧ 3 - 2 * r₁ - (r₂ - r₁ ^ 2) ≤ 1 / p)) ∧
    ((0 ≤ r₁ ∧ 0 ≤ r₂ - r₁ ^ 2 ∧ r₁ + (r₂ - r₁ ^ 2) < 1 ∧ 3 - 2 * r₁ - (r₂ - r₁ ^ 2) ≤ 1 / p) ↔
      ((∀ z : Fin 3 → Bool, 0 ≤ wordProb p r z) ∧
        0 < wordProb p r (fun t : Fin 3 => decide (t = 0)))) := by
  dsimp only
  have h1p_gt2 : (2 : ℝ) < 1 / p := by
    rw [lt_div_iff₀ hp0]; linarith
  constructor
  · have hadm := admissible_three_round_iff hp0 (by linarith : p < 1) (r 1) (r 2)
    dsimp only at hadm
    rw [hadm]
    constructor
    · rintro ⟨hf1, hf2, hτ, (⟨hτpos, hineq⟩ | ⟨hτ0, hmean⟩)⟩
      · exact ⟨hf1, hf2, by linarith, hineq⟩
      · exfalso; linarith
    · rintro ⟨hf1, hf2, hlt1, hineq⟩
      exact ⟨hf1, hf2, by linarith, Or.inl ⟨by linarith, hineq⟩⟩
  · constructor
    · rintro ⟨hf1, hf2, hlt1, hineq⟩
      have hτpos : 0 < 1 - r 1 - (r 2 - r 1 ^ 2) := by linarith
      have hf1_le1 : r 1 ≤ 1 := by linarith
      have h000 : 0 ≤ 1 - p * (3 - 2 * r 1 - (r 2 - r 1 ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hp0)
        rw [mul_one_div_cancel (ne_of_gt hp0)] at hmul
        linarith
      constructor
      · intro z
        rw [wordProb_three]
        cases z 0 <;> cases z 1 <;> cases z 2
        · exact h000
        · exact mul_nonneg (le_of_lt hp0) (le_of_lt hτpos)
        · exact mul_nonneg (le_of_lt hp0) (sq_nonneg _)
        · exact mul_nonneg (mul_nonneg (le_of_lt hp0) hf1) (sub_nonneg.mpr hf1_le1)
        · exact mul_nonneg (le_of_lt hp0) (le_of_lt hτpos)
        · exact mul_nonneg (le_of_lt hp0) hf2
        · exact mul_nonneg (mul_nonneg (le_of_lt hp0) hf1) (sub_nonneg.mpr hf1_le1)
        · exact mul_nonneg (le_of_lt hp0) (sq_nonneg _)
      · rw [wordProb_three]
        simp only [Fin.isValue, decide_true, Fin.reduceEq, decide_false]
        exact mul_pos hp0 hτpos
    · rintro ⟨hall, h100⟩
      have h000 := hall (fun _ => false)
      have h101 := hall (fun t => decide (t = 0 ∨ t = 2))
      have h110 := hall (fun t => decide (t = 0 ∨ t = 1))
      rw [wordProb_three] at h000 h101 h110 h100
      simp only [Fin.isValue, decide_true, Fin.reduceEq, decide_false, or_false, or_true]
        at h000 h101 h110 h100
      have hτpos : 0 < 1 - r 1 - (r 2 - r 1 ^ 2) := (mul_pos_iff_of_pos_left hp0).mp h100
      have hf2 : 0 ≤ r 2 - r 1 ^ 2 := nonneg_of_mul_nonneg_right h101 hp0
      have hf1_mul : 0 ≤ r 1 * (1 - r 1) := by
        have : 0 ≤ p * (r 1 * (1 - r 1)) := by linarith
        exact nonneg_of_mul_nonneg_right this hp0
      have hf1_lt1 : r 1 < 1 := by linarith
      have hf1 : 0 ≤ r 1 := nonneg_of_mul_nonneg_left hf1_mul (sub_pos.mpr hf1_lt1)
      have hineq : 3 - 2 * r 1 - (r 2 - r 1 ^ 2) ≤ 1 / p := by
        rw [le_div_iff₀ hp0]; linarith
      exact ⟨hf1, hf2, by linarith, hineq⟩

/-- **Explicit non-admissibility counterexample (SI Section B.3)**:
At `(p, r₁, r₂) = (1/10, 0, 1)`, all eight three-round word probabilities are nonnegative
(`P(000) = 4/5`, `P(101) = P(010) = 1/10`, and all five remaining words equal `0`), yet NO
stationary renewal `WaitingTimeLaw` with `rate = 1/10`, `r₁ = 0`, `r₂ = 1` exists (indeed any
`WaitingTimeLaw` with `r₁ = 0` and `r₂ = 1` is forced to satisfy `L.pmf 2 = 1` and `L.rate = 1/2`). -/
theorem non_admissible_counterexample :
    let r : ℕ → ℝ := fun k => if k = 2 then 1 else 0
    (∀ z : Fin 3 → Bool, 0 ≤ wordProb (1 / 10) r z) ∧
    wordProb (1 / 10) r (fun _ : Fin 3 => false) = 4 / 5 ∧
    wordProb (1 / 10) r (fun t : Fin 3 => decide (t = 0 ∨ t = 2)) = 1 / 10 ∧
    wordProb (1 / 10) r (fun t : Fin 3 => decide (t = 1)) = 1 / 10 ∧
    (∀ z : Fin 3 → Bool,
      z ≠ (fun _ => false) →
      z ≠ (fun t => decide (t = 0 ∨ t = 2)) →
      z ≠ (fun t => decide (t = 1)) →
      wordProb (1 / 10) r z = 0) ∧
    (∀ L : WaitingTimeLaw, returnProb L.pmf 1 = 0 → returnProb L.pmf 2 = 1 →
      L.pmf 2 = 1 ∧ L.rate = 1 / 2) ∧
    ¬ ∃ L : WaitingTimeLaw, L.rate = 1 / 10 ∧ returnProb L.pmf 1 = 0 ∧ returnProb L.pmf 2 = 1 := by
  dsimp only
  set r : ℕ → ℝ := fun k => if k = 2 then 1 else 0
  have hr1 : r 1 = 0 := by simp [r]
  have hr2 : r 2 = 1 := by simp [r]
  have hforced : ∀ L : WaitingTimeLaw, returnProb L.pmf 1 = 0 → returnProb L.pmf 2 = 1 →
      L.pmf 2 = 1 ∧ L.rate = 1 / 2 := by
    intro L h1 h2
    have hf1 : L.pmf 1 = 0 := by rw [← returnProb_one L.pmf, h1]
    have hf2 : L.pmf 2 = 1 := by rw [pmf_two_eq_returnProb_sub_sq L.pmf, h1, h2]; norm_num
    have hother : ∀ w : ℕ, w ≠ 2 → L.pmf w = 0 := by
      intro w hw
      have hsub := L.sum_pmf_le_one ({w, 2} : Finset ℕ)
      rw [Finset.sum_pair hw, hf2] at hsub
      linarith [L.pmf_nonneg w]
    have hmean : L.mean = 2 := by
      unfold WaitingTimeLaw.mean
      rw [tsum_eq_single 2 (fun w hw => by rw [hother w hw, mul_zero]), hf2]
      norm_num
    exact ⟨hf2, by rw [WaitingTimeLaw.rate, hmean]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hforced, ?_⟩
  · intro z
    rw [wordProb_three, hr1, hr2]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> norm_num
  · rw [wordProb_three, hr1, hr2]; norm_num
  · rw [wordProb_three, hr1, hr2]
    simp only [Fin.isValue, decide_true, Fin.reduceEq, decide_false, or_false, or_true]
    norm_num
  · rw [wordProb_three, hr1, hr2]
    simp only [Fin.isValue, decide_true, Fin.reduceEq, decide_false]
    norm_num
  · intro z h0 h101 h010
    rw [wordProb_three, hr1, hr2]
    cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hz2 : z 2
    · exfalso; apply h0; funext t; fin_cases t <;> simp [hz0, hz1, hz2]
    · norm_num
    · exfalso; apply h010; funext t; fin_cases t <;> simp [hz0, hz1, hz2]
    · norm_num
    · norm_num
    · exfalso; apply h101; funext t; fin_cases t <;> simp [hz0, hz1, hz2]
    · norm_num
    · norm_num
  · rintro ⟨L, hrate, h1, h2⟩
    have := (hforced L h1 h2).2
    linarith

/-! ### 5. Spitz parity-inversion identity from microscopic XOR detectors (SI Section E.3) -/

/-- Bernoulli bit probability `ℙ(B = b)` for `B ~ Bernoulli(q)`. -/
def bernBit (q : ℝ) (b : Bool) : ℝ :=
  if b then q else 1 - q

/-- Joint probability of three independent Bernoulli bits `(B_a, B_b, S)` with parameters
`(q_a, q_b, p_ab)` generating detectors `D_a = B_a ⊕ S` and `D_b = B_b ⊕ S`. -/
def spitzJointProb (q_a q_b p_ab : ℝ) (ba bb s : Bool) : ℝ :=
  bernBit q_a ba * bernBit q_b bb * bernBit p_ab s

/-- Microscopic firing rate `μ_a = 𝔼[D_a]` where `D_a = B_a ⊕ S`. -/
def spitzMeanA (q_a q_b p_ab : ℝ) : ℝ :=
  ∑ ba : Bool, ∑ bb : Bool, ∑ s : Bool,
    spitzJointProb q_a q_b p_ab ba bb s * (if xor ba s then 1 else 0)

/-- Microscopic firing rate `μ_b = 𝔼[D_b]` where `D_b = B_b ⊕ S`. -/
def spitzMeanB (q_a q_b p_ab : ℝ) : ℝ :=
  ∑ ba : Bool, ∑ bb : Bool, ∑ s : Bool,
    spitzJointProb q_a q_b p_ab ba bb s * (if xor bb s then 1 else 0)

/-- Microscopic detector covariance `c_ab = 𝔼[D_a D_b] - 𝔼[D_a] 𝔼[D_b]`. -/
def spitzCov (q_a q_b p_ab : ℝ) : ℝ :=
  (∑ ba : Bool, ∑ bb : Bool, ∑ s : Bool,
    spitzJointProb q_a q_b p_ab ba bb s * (if xor ba s ∧ xor bb s then 1 else 0)) -
  spitzMeanA q_a q_b p_ab * spitzMeanB q_a q_b p_ab

lemma spitzMeanA_eq (q_a q_b p_ab : ℝ) :
    spitzMeanA q_a q_b p_ab = q_a * (1 - p_ab) + (1 - q_a) * p_ab := by
  unfold spitzMeanA spitzJointProb bernBit
  simp
  ring

lemma spitzMeanB_eq (q_a q_b p_ab : ℝ) :
    spitzMeanB q_a q_b p_ab = q_b * (1 - p_ab) + (1 - q_b) * p_ab := by
  unfold spitzMeanB spitzJointProb bernBit
  simp
  ring

lemma spitzCov_eq (q_a q_b p_ab : ℝ) :
    spitzCov q_a q_b p_ab = p_ab * (1 - p_ab) * (1 - 2 * q_a) * (1 - 2 * q_b) := by
  unfold spitzCov
  rw [spitzMeanA_eq, spitzMeanB_eq]
  unfold spitzJointProb bernBit
  simp
  ring

/-- **Spitz parity-inversion identity (SI Section E.3)**:
For two detectors `D_a = B_a ⊕ S`, `D_b = B_b ⊕ S` generated by XOR-ing an independent shared
pair-flip mechanism `S ~ Bernoulli(p_ab)` onto independent background flips `B_a ~ Bernoulli(q_a)`
and `B_b ~ Bernoulli(q_b)` (`q_a, q_b, p_ab < 1/2`), the microscopic firing rates
`μ_a = spitzMeanA`, `μ_b = spitzMeanB` and covariance `c_ab = spitzCov` satisfy the exact
inversion formula
`p_ab = (1 / 2) * (1 - √(1 - 4 c_ab / ((1 - 2 μ_a)(1 - 2 μ_b) + 4 c_ab)))`. -/
theorem spitz_parity_inversion {q_a q_b p_ab : ℝ}
    (hq_a : q_a < 1 / 2) (hq_b : q_b < 1 / 2) (hp1 : p_ab < 1 / 2) :
    let μ_a := spitzMeanA q_a q_b p_ab
    let μ_b := spitzMeanB q_a q_b p_ab
    let c_ab := spitzCov q_a q_b p_ab
    (1 - 2 * μ_a) * (1 - 2 * μ_b) + 4 * c_ab = (1 - 2 * q_a) * (1 - 2 * q_b) ∧
    (1 / 2 : ℝ) * (1 - Real.sqrt (1 - 4 * c_ab / ((1 - 2 * μ_a) * (1 - 2 * μ_b) + 4 * c_ab))) =
      p_ab := by
  dsimp only
  rw [spitzMeanA_eq, spitzMeanB_eq, spitzCov_eq]
  have hden : (1 - 2 * (q_a * (1 - p_ab) + (1 - q_a) * p_ab)) *
        (1 - 2 * (q_b * (1 - p_ab) + (1 - q_b) * p_ab)) +
        4 * (p_ab * (1 - p_ab) * (1 - 2 * q_a) * (1 - 2 * q_b)) =
      (1 - 2 * q_a) * (1 - 2 * q_b) := by ring
  refine ⟨hden, ?_⟩
  rw [hden]
  have hne : (1 - 2 * q_a) * (1 - 2 * q_b) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  have hquot : 4 * (p_ab * (1 - p_ab) * (1 - 2 * q_a) * (1 - 2 * q_b)) /
      ((1 - 2 * q_a) * (1 - 2 * q_b)) = 4 * p_ab * (1 - p_ab) := by
    rw [div_eq_iff hne]; ring
  rw [hquot]
  have hsq : 1 - 4 * p_ab * (1 - p_ab) = (1 - 2 * p_ab) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * p_ab)]
  ring

end RenewalQEC
