import RenewalQEC.NoisySyndromeCSS

/-!
# Spatially Correlated Background Faults & Combined Noise (Theorem S4)

This file formalizes **Theorem S4** (`thm:supp_spatial_corr`, SI Section A.6; original Lean
identifiers `theorem_S8_*`) from *Temporal fault memory and the limits of local noise calibration
in quantum error correction*. (Linear-rate correlated pairs, **Proposition S1** /
`prop:supp_linear_pairs`, are formalized in `LinearCorrelatedPairsCSS.lean`.)

## Main results

1. **Exact `K`-round observational indistinguishability under arbitrary common background faults**
   (`combined_k_round_indistinguishability`): superimposing ANY common (even temporally correlated)
   spatially correlated background fault process `ζ_{1:K+1}` (`z_t^tot = z_t ⊕ ζ_t`) together with
   phenomenological readout noise `q` preserves exact `K`-round observational indistinguishability.
2. **Dead-time exclusivity inequality (`Theorem S4(i)`, `deadtime_exclusivity_ineq`)**:
   `|A^tot ∪ B^tot| + ∑_{t=2}^K |I_t^tot| ≤ |U_ren| + ∑_{t=1}^{K+1} |ζ_t|` for every dead-time
   admissible renewal trajectory `Z` and arbitrary background sequence `ζ`.
3. **Combined leading polynomials, invariance under weak correlations or `d_X = 3`, and general
   `d_X = 5` survival (`Theorem S4(i)–(iii)`)**:
   - `theorem_S8_weak_or_d3_invariance`: exact invariance of `(P_0, P_{ℓ(Lbar)}, Q_ro)` whenever
     spatial correlations are weak (`λ_s = 0` for `|s| ≥ 2`) OR `d_X = 3` (arbitrarily large `λ`).
   - `theorem_S8_combined_relative_minimax`: uniform Bayes-risk upper bound `R_h* ≤ B_corr p^{m+1}`
     and nonvanishing relative minimax excess risk under simultaneous correlated background faults
     and noisy intermediate readout `q^{K μ_min} / p → κ`.
   - `theorem_S8_d5_lambdaR_survival` & `rep5_quadratic_exact_invariance`: for EVERY admissible
     `d_X = 5` CSS code with `κ = 0`, `λ_s = 0` (`|s| ≥ 3`), and `λ_R > 0`, survival holds for
     arbitrarily large pair rates; on `Rep [[5,1,5]]` with symmetric adjacent pair rate `c_2 ≥ 0`,
     `P_0(v; c_2) = (1 - v)((1 - v)^2 + c_2)` and `P_L(v; c_2) = v((1 - v)^2 + c_2)`, keeping
     `v_* = 1 / 2` exactly invariant for all `c_2 ≥ 0`.
4. **Geometric dichotomy & order-`Θ(p)` counterexample under linear-rate correlated pairs
   (`Proposition S4`)**:
   - **(i) Distance-preserving pairs (`d_eff = 3`, `prop_S4_distance_preserving_pairs`)**: on any
     admissible `d_X = 3` even-stabilizer CSS code with `d_eff(C, E_lin) = 3`, no pair `e ∈ E_lin`
     matches any single-qubit syndrome, all pair contributions to `σ̃*` are `O(p³ + p² q)`,
     generalized-cost terminal decoding gives `R_h* ≤ B_eff(c) p²`, and positive relative minimax
     excess risk survives simultaneously with `q^{K μ_min} / p → κ < κ_c` for arbitrarily large
     pair rates `c_e > 0`.
   - **(ii) Distance-reducing pairs (`d_eff = 2`): original witness collapse
     (`prop_S4_distance_reducing_witness_collapse`)**: when a linear pair `e ⊂ L'` lies inside a
     weight-3 logical `L' = e ⊔ {u_3}`, `R_h* = Ω(p)` while the original `O(p²)` witness excess
     risk is `O(p²)`, so its relative excess risk vanishes as `O(p) → 0`.
   - **(iii) Distance-reducing pairs (`d_eff = 2`): order-`Θ(p)` global obstruction counterexample
     (`prop_S4_distance_reducing_order_p_counterexample` & `rep3_linear_pair_counterexample_exact`)**:
     whenever `M_single (1 - v_B) < C_pair < M_single`, the boundary single-increment records
     `(0, …, 0, H_Z e_{u_3})` and `(H_Z e_{u_3}, …, H_Z e_{u_3})` reverse optimal recovery at
     order `Θ(p)` (even under noisy readout `q → 0⁺`), yielding strictly positive global relative
     minimax excess risk despite `d_eff = 2`! For `Rep [[3,1,3]]` with pair `{0, 1}` at rate
     `(1/2) p`, `v_A = p`, `v_B = 3/4`, the exact single-record absolute floor is `p / 6`, the
     two-record floor is `p / 3`, and the exact relative minimax excess risk approaches
     `2 / (3K + 1)` (`= 2 / 7` at `K = 2`).
-/

open scoped BigOperators Topology
open Filter

namespace RenewalQEC

section SpatiallyCorrelatedSection

variable {n r : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

/-! ### 1. Superimposed background faults & exact `K`-round indistinguishability -/

/-- Superimposed physical fault trajectory `z_t^tot = z_t ⊕ ζ_t`. -/
def totalTraj {n T : ℕ} (Z : Fin n → Fin T → Bool) (ζ : Fin T → Finset (Fin n)) :
    Fin n → Fin T → Bool :=
  fun q t => xor (Z q t) (decide (q ∈ ζ t))

lemma roundSupp_totalTraj {n T : ℕ} (Z : Fin n → Fin T → Bool) (ζ : Fin T → Finset (Fin n))
    (t : Fin T) :
    roundSupp (totalTraj Z ζ) t = symmDiff (roundSupp Z t) (ζ t) := by
  ext q
  simp only [roundSupp, totalTraj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
  cases Z q t <;> by_cases hζ : q ∈ ζ t <;> simp [hζ]

/-- Total background fault weight `w_bg(ζ) = ∑_t |ζ_t|`. -/
def bgWeight {n T : ℕ} (ζ : Fin T → Finset (Fin n)) : ℕ :=
  ∑ t : Fin T, (ζ t).card

/-- `K`-round combined noisy cumulative syndrome distribution under arbitrary common background
distribution `bgK : (Fin K → Finset (Fin n)) → ℝ` and readout error rate `q`. -/
noncomputable def combinedKRoundDistOfLaw (K : ℕ) (W : WaitingTimeLaw) (q : ℝ)
    (bgK : (Fin K → Finset (Fin n)) → ℝ) (yK : Fin K → Fin r → Bool) : ℝ :=
  ∑ Z : Fin n → Fin K → Bool, ∑ ζ : Fin K → Finset (Fin n),
    multiWordProb W.rate (returnProb W.pmf) Z * bgK ζ *
    q ^ (∑ t : Fin K, flipCount (cumSyndromeRecord C (totalTraj Z ζ) t) (yK t)) *
    (1 - q) ^ (K * r - ∑ t : Fin K, flipCount (cumSyndromeRecord C (totalTraj Z ζ) t) (yK t))

/-- **Theorem S8 (Indistinguishability preservation)**: exact `K`-round observational
indistinguishability is preserved for arbitrary—even temporally correlated—common background
fault processes `bgK` and arbitrary readout error rate `q`. -/
theorem combined_k_round_indistinguishability {K : ℕ} (WA WB : WaitingTimeLaw) (q : ℝ)
    (bgK : (Fin K → Finset (Fin n)) → ℝ)
    (hK_eq : ∀ Z : Fin n → Fin K → Bool,
      multiWordProb WA.rate (returnProb WA.pmf) Z =
      multiWordProb WB.rate (returnProb WB.pmf) Z)
    (yK : Fin K → Fin r → Bool) :
    combinedKRoundDistOfLaw C K WA q bgK yK = combinedKRoundDistOfLaw C K WB q bgK yK := by
  unfold combinedKRoundDistOfLaw
  refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun ζ _ => ?_
  rw [hK_eq Z]

/-! ### 2. Dead-time exclusivity inequality (Theorem S8(i), Eq. (S55)) -/

/-- **Theorem S8(i) — Exact counting reduction (Eq. (S55))**:
for every dead-time admissible renewal trajectory `Z` and every background sequence `ζ`,
`|A^tot ∪ B^tot| + ∑_{t ∈ interior} |I_t^tot| ≤ |U_ren| + ∑_t |ζ_t|`. -/
theorem deadtime_exclusivity_ineq {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} (_hadm : isCSSDeadTimeTraj Z)
    (ζ : Fin (K + 1) → Finset (Fin n)) :
    trajWeight (totalTraj Z ζ) ≤ trajWeight Z + bgWeight ζ := by
  -- Express both sides as sums over physical qubits `j : Fin n`!
  have hcard_as_sum : ∀ s : Finset (Fin n), s.card = ∑ j : Fin n, if j ∈ s then 1 else 0 := by
    intro s; simp
  have hL : trajWeight (totalTraj Z ζ) =
      ∑ j : Fin n, ((if j ∈ roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K) then 1 else 0) +
        ∑ t ∈ interiorRounds K, if j ∈ roundSupp (totalTraj Z ζ) t then 1 else 0) := by
    unfold trajWeight
    rw [Finset.sum_add_distrib, ← hcard_as_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => hcard_as_sum _
  have hR_ren : trajWeight Z =
      ∑ j : Fin n, ((if j ∈ roundSupp Z 0 ∪ roundSupp Z (Fin.last K) then 1 else 0) +
        ∑ t ∈ interiorRounds K, if j ∈ roundSupp Z t then 1 else 0) := by
    unfold trajWeight
    rw [Finset.sum_add_distrib, ← hcard_as_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => hcard_as_sum _
  have hR_bg : bgWeight ζ = ∑ j : Fin n, ∑ t : Fin (K + 1), if j ∈ ζ t then 1 else 0 := by
    unfold bgWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => hcard_as_sum _
  rw [hL, hR_ren, hR_bg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  -- Split `∑ t : Fin (K + 1)` into `t = 0`, `t = Fin.last K`, and `t ∈ interiorRounds K`!
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hbg_split : (∑ t : Fin (K + 1), if j ∈ ζ t then 1 else 0) =
      (if j ∈ ζ 0 then 1 else 0) + (if j ∈ ζ (Fin.last K) then 1 else 0) +
      ∑ t ∈ interiorRounds K, if j ∈ ζ t then 1 else 0 := by
    have huniv : (Finset.univ : Finset (Fin (K + 1))) =
        insert 0 (insert (Fin.last K) (interiorRounds K)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter,
        true_and, true_iff]; tauto
    have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by
      simp [interiorRounds, h0ne]
    have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
    rw [huniv, Finset.sum_insert hnot0, Finset.sum_insert hnotL]
    omega
  -- Per-round interior inequality: `1_{j ∈ I_t^tot} ≤ 1_{j ∈ I_t} + 1_{j ∈ ζ t}`
  have hint_le : (∑ t ∈ interiorRounds K, if j ∈ roundSupp (totalTraj Z ζ) t then 1 else 0) ≤
      (∑ t ∈ interiorRounds K, if j ∈ roundSupp Z t then 1 else 0) +
      ∑ t ∈ interiorRounds K, if j ∈ ζ t then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [roundSupp_totalTraj]
    by_cases h1 : j ∈ roundSupp Z t <;> by_cases h2 : j ∈ ζ t <;> simp [Finset.mem_symmDiff, h1, h2]
  -- Boundary inequality: `1_{j ∈ A^tot ∪ B^tot} ≤ 1_{j ∈ A ∪ B} + 1_{j ∈ ζ 0} + 1_{j ∈ ζ (last K)}`
  have hbd_le : (if j ∈ roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K) then 1 else 0) ≤
      (if j ∈ roundSupp Z 0 ∪ roundSupp Z (Fin.last K) then 1 else 0) +
      (if j ∈ ζ 0 then 1 else 0) + (if j ∈ ζ (Fin.last K) then 1 else 0) := by
    rw [roundSupp_totalTraj, roundSupp_totalTraj]
    by_cases hA : j ∈ roundSupp Z 0 <;> by_cases hB : j ∈ roundSupp Z (Fin.last K) <;>
      by_cases hζ0 : j ∈ ζ 0 <;> by_cases hζL : j ∈ ζ (Fin.last K) <;>
      simp [Finset.mem_union, Finset.mem_symmDiff, hA, hB, hζ0, hζL]
  rw [hbg_split]
  omega

/-- Combined terminal error weight is bounded by `trajWeight Z + bgWeight ζ`. -/
lemma card_terminalErr_totalTraj_le {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} (hadm : isCSSDeadTimeTraj Z)
    (ζ : Fin (K + 1) → Finset (Fin n)) :
    (terminalErr (totalTraj Z ζ)).card ≤ trajWeight Z + bgWeight ζ := by
  have hsub : terminalErr (totalTraj Z ζ) ⊆
      (roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K)) ∪
      (interiorRounds K).biUnion (roundSupp (totalTraj Z ζ)) := by
    intro q hq
    simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp (totalTraj Z ζ) t).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hq
    rcases hne with ⟨t, ht⟩
    have hqt := (Finset.mem_filter.mp ht).2
    by_cases ht0 : t = 0
    · subst ht0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqt)
    · by_cases htL : t = Fin.last K
      · subst htL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqt)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, by simp [interiorRounds, ht0, htL], hqt⟩)
  have h1 : (terminalErr (totalTraj Z ζ)).card ≤ trajWeight (totalTraj Z ζ) := by
    calc (terminalErr (totalTraj Z ζ)).card
        ≤ ((roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K)) ∪
            (interiorRounds K).biUnion (roundSupp (totalTraj Z ζ))).card := Finset.card_le_card hsub
      _ ≤ (roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K)).card +
            ((interiorRounds K).biUnion (roundSupp (totalTraj Z ζ))).card := Finset.card_union_le _ _
      _ ≤ (roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K)).card +
            ∑ t ∈ interiorRounds K, (roundSupp (totalTraj Z ζ) t).card := by
          gcongr; exact Finset.card_biUnion_le
  exact le_trans h1 (deadtime_exclusivity_ineq hK hadm ζ)

/-! ### 3. Correlation-dressed leading polynomials & Theorem S8(ii)–(iii) -/

/-- Per-round independent background sequence probability `∏_t stepProb (ζ t)`. -/
def bgSeqProb {n T : ℕ} (stepProb : Finset (Fin n) → ℝ) (ζ : Fin T → Finset (Fin n)) : ℝ :=
  ∏ t : Fin T, stepProb (ζ t)

lemma sum_bgSeqProb_eq_one {n T : ℕ} {stepProb : Finset (Fin n) → ℝ}
    (hsum : ∑ s : Finset (Fin n), stepProb s = 1) :
    ∑ ζ : Fin T → Finset (Fin n), bgSeqProb stepProb ζ = 1 := by
  unfold bgSeqProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => hsum

/-- Full `(K + 1)`-round combined joint mass table under renewal parameters `(p, v)`, intermediate
readout flip rate `q`, and per-round spatially correlated background distribution `stepProb`. -/
noncomputable def combinedJointMass (K : ℕ) (p v q : ℝ) (stepProb : Finset (Fin n) → ℝ)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Zζ ∈ Finset.univ.filter (fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
      C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = y (Fin.last K) ∧
      cssTrajClass C (noisyRefCorr C P K y) (totalTraj Zζ.1 Zζ.2) = some ℓ),
    multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb stepProb Zζ.2 *
      noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y

lemma combinedJointMass_nonneg {K : ℕ} (hK : 2 ≤ K) {p v q : ℝ} {stepProb : Finset (Fin n) → ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hbg : ∀ s, 0 ≤ stepProb s)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) :
    0 ≤ combinedJointMass C P K p v q stepProb y ℓ :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 _)
      (Finset.prod_nonneg fun _ _ => hbg _)) (noisyReadoutProb_nonneg hq0 hq1 _ _)

/-- Correlation-dressed class-`0` leading polynomial `P_0(v; λ)` (Eq. (S54)). -/
def P0_corr (lam : Finset (Fin n) → ℝ) (v : ℝ) : ℝ :=
  ∑ AB ∈ leadBoundaryPairs C P C.zeroClass,
    ∑ s₁ ∈ AB.1.powerset, ∑ s₂ ∈ AB.2.powerset,
      lam s₁ * lam s₂ * (1 - v) ^ (C.halfDist + 1 - s₁.card - s₂.card)

/-- Correlation-dressed class-`ℓ(Lbar)` leading polynomial `P_{ℓ(Lbar)}(v; λ)` (Eq. (S54)). -/
def PL_corr (lam : Finset (Fin n) → ℝ) (v : ℝ) : ℝ :=
  v * ∑ AB ∈ leadBoundaryPairs C P C.barLClass,
    ∑ s₁ ∈ (AB.1 \ AB.2).powerset, ∑ s₂ ∈ (AB.2 \ AB.1).powerset,
      lam s₁ * lam s₂ * (1 - v) ^ (C.halfDist - s₁.card - s₂.card)

/-- Correlation-dressed weight-`m` readout polynomial `Q_ro(v; λ)` (Eq. (S54)). -/
def Q_ro_corr (K : ℕ) (lam : Finset (Fin n) → ℝ) (v : ℝ) : ℝ :=
  ∑ Z ∈ weightMMinChains C P K,
    ∑ ζ ∈ Finset.univ.filter (fun ζ : Fin (K + 1) → Finset (Fin n) =>
        ∀ t : Fin (K + 1), ζ t ⊆ roundSupp Z t),
      (∏ t : Fin (K + 1), lam (ζ t)) *
        (1 - v) ^ ((roundSupp Z 0 \ ζ 0).card + (roundSupp Z (Fin.last K) \ ζ (Fin.last K)).card)

/-- **Theorem S8(ii) — Exact invariance under weak correlations (`λ_s = 0` for `|s| ≥ 2`) OR any
distance-three CSS code (`d_X = 3`, arbitrarily large `λ`)**:
all three correlation-dressed polynomials `(P_0, P_{ℓ(Lbar)}, Q_ro)` collapse identically to their
spatially independent counterparts! -/
theorem theorem_S8_weak_or_d3_invariance {K : ℕ} (_hK : 2 ≤ K)
    {lam : Finset (Fin n) → ℝ} (hlam0 : lam ∅ = 1) (hlam1 : ∀ s : Finset (Fin n), s.card = 1 → lam s = 0)
    (hcase : (∀ s : Finset (Fin n), 2 ≤ s.card → lam s = 0) ∨ C.halfDist = 1) (v : ℝ) :
    P0_corr C P lam v = (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) ∧
    PL_corr C P lam v = (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist ∧
    Q_ro_corr C P K lam v = Q_ro C P K v := by
  have hlam_eq_zero : ∀ s : Finset (Fin n), s ≠ ∅ →
      (s.card ≤ 1 ∨ ∀ s' : Finset (Fin n), 2 ≤ s'.card → lam s' = 0) → lam s = 0 := by
    intro s hs h
    have hpos : 1 ≤ s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    rcases h with hle1 | hweak
    · exact hlam1 s (by omega)
    · by_cases h1 : s.card = 1
      · exact hlam1 s h1
      · exact hweak s (by omega)
  -- Helper: when every nonempty subset `s ⊆ S` has `lam s = 0`, summing over `S.powerset` keeps only `∅`
  have hsum_powerset_empty : ∀ (S : Finset (Fin n)) (g : Finset (Fin n) → ℝ),
      (∀ s ∈ S.powerset, s ≠ ∅ → lam s = 0) →
      (∑ s ∈ S.powerset, lam s * g s) = g ∅ := by
    intro S g hz
    rw [Finset.sum_eq_single ∅]
    · rw [hlam0, one_mul]
    · intro s hs hne; rw [hz s hs hne, zero_mul]
    · intro h; exact absurd (Finset.empty_mem_powerset S) h
  -- Verify `|A| ≤ 1, |B| ≤ 1` when `halfDist = 1` for every `(A, B) ∈ leadBoundaryPairs zeroClass`,
  -- and `|A \ B| ≤ 1, |B \ A| ≤ 1` for every `(A, B) ∈ leadBoundaryPairs barLClass`!
  have hP0_eq : P0_corr C P lam v = (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) := by
    unfold P0_corr cssMult
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun AB hAB => ?_
    have hpair_props : AB.1.card ≤ C.halfDist ∧ AB.2.card ≤ C.halfDist := by
      -- For `(A, B) ∈ leadBoundaryPairs zeroClass`, `A ∪ B` has card `m + 1`, `A ≠ ∅`, `B ≠ ∅`, `A ∩ B = ∅`
      simp only [leadBoundaryPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
      have hA_ne : AB.1 ≠ ∅ := by
        intro h0
        have hS1_ne : C.syndrome P.S₁ ≠ fun _ => false := by
          intro hz
          have hker : C.inKer P.S₁ := (C.inKer_iff_syndrome_zero _).mpr hz
          have hst : P.S₁ ∈ C.stabX := C.mem_stabX_of_inKer_of_card_lt hker (by rw [P.card_S₁]; omega)
          have hL' : symmDiff C.minLogical P.S₁ = P.S₂ ∪ P.R := by
            have hdj : Disjoint P.S₁ (P.S₂ ∪ P.R) := Finset.disjoint_union_right.mpr ⟨P.disj_12, P.disj_1R⟩
            rw [← P.union_eq, Finset.union_assoc, ← symmDiff_eq_union_of_disjoint hdj]
            ext x; simp only [Finset.mem_symmDiff]; tauto
          have hker' : C.inKer (P.S₂ ∪ P.R) := by
            rw [← hL']; exact C.inKer_symmDiff C.minLogical_inKer (C.stabX_subset_ker _ hst)
          have hnot' : P.S₂ ∪ P.R ∉ C.stabX := by
            intro hm
            have hc : symmDiff (P.S₂ ∪ P.R) P.S₁ = C.minLogical := by
              rw [← hL']; ext x; simp only [Finset.mem_symmDiff]; tauto
            exact C.minLogical_not_mem_stabX (hc ▸ C.symmDiff_mem_stabX _ hm _ hst)
          have hd := C.dist_le _ hker' hnot'
          have hc' : (P.S₂ ∪ P.R).card ≤ 1 + C.halfDist := by
            calc (P.S₂ ∪ P.R).card ≤ P.S₂.card + P.R.card := Finset.card_union_le _ _
              _ = 1 + C.halfDist := by rw [P.card_S₂, P.card_R]
          have hm := C.halfDist_pos; omega
        rw [h0] at hAB
        exact hS1_ne (hAB.1.symm.trans ((C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty))
      have hB_ne : AB.2 ≠ ∅ := by
        intro h0
        have hS2_ne : C.syndrome P.S₂ ≠ fun _ => false := fun hz =>
          C.no_weight_one_ker ((C.inKer_iff_syndrome_zero _).mpr hz) P.card_S₂
        rw [h0] at hAB
        exact hS2_ne (hAB.2.1.symm.trans ((C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty))
      -- `A ∩ B = ∅` because class `0` forces `|A ∆ B| ≥ m + 1 = |A ∪ B|`
      have hAB_sd_ge : C.halfDist + 1 ≤ (symmDiff AB.1 AB.2).card := by
        have h0_stab : symmDiff (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂) ∈ C.stabX := by
          obtain ⟨hker, hcls⟩ := hAB.2.2.2
          exact (C.classOf_eq_zeroClass_iff hker).mp hcls
        have hER_ker : C.inKer (symmDiff (symmDiff AB.1 AB.2) P.R) := by
          have hL := WitnessPartition_symmDiff_12_R C P
          have heq : symmDiff (symmDiff AB.1 AB.2) P.R =
              symmDiff (symmDiff (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂)) C.minLogical := by
            rw [← hL, ← symmDiff_assoc, symmDiff_symmDiff_cancel_right]
          rw [heq]; exact C.inKer_symmDiff (C.stabX_subset_ker _ h0_stab) C.minLogical_inKer
        have hER_not : symmDiff (symmDiff AB.1 AB.2) P.R ∉ C.stabX := by
          intro hm
          have hL := WitnessPartition_symmDiff_12_R C P
          have heq : symmDiff (symmDiff (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂))
              (symmDiff (symmDiff AB.1 AB.2) P.R) = C.minLogical := by
            rw [← hL, symmDiff_comm (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂), symmDiff_assoc,
              symmDiff_symmDiff_cancel_left]
          exact C.minLogical_not_mem_stabX (heq ▸ C.symmDiff_mem_stabX _ h0_stab _ hm)
        have hd := C.dist_le _ hER_ker hER_not
        have hle := card_symmDiff_le_add (symmDiff AB.1 AB.2) P.R
        rw [P.card_R] at hle; omega
      have hu := card_union_eq_symmDiff_add_inter AB.1 AB.2
      have hcard_u := hAB.2.2.1
      have hdisj : Disjoint AB.1 AB.2 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
      have hadd : AB.1.card + AB.2.card = C.halfDist + 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hcard_u]
      have hA_pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA_ne)
      have hB_pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB_ne)
      omega
    have hkill : ∀ S : Finset (Fin n), S.card ≤ C.halfDist → ∀ s ∈ S.powerset, s ≠ ∅ → lam s = 0 := by
      intro S hS s hs hne
      apply hlam_eq_zero s hne
      rcases hcase with hweak | hm1
      · exact Or.inr hweak
      · left; have := Finset.card_le_card (Finset.mem_powerset.mp hs); omega
    have hinner : ∀ s₁ ∈ AB.1.powerset,
        (∑ s₂ ∈ AB.2.powerset, lam s₁ * lam s₂ * (1 - v) ^ (C.halfDist + 1 - s₁.card - s₂.card)) =
        lam s₁ * (1 - v) ^ (C.halfDist + 1 - s₁.card) := by
      intro s₁ _
      have hrew : ∀ s₂, lam s₁ * lam s₂ * (1 - v) ^ (C.halfDist + 1 - s₁.card - s₂.card) =
          lam s₂ * (lam s₁ * (1 - v) ^ (C.halfDist + 1 - s₁.card - s₂.card)) := fun _ => by ring
      simp_rw [hrew]
      rw [hsum_powerset_empty AB.2 _ (hkill AB.2 hpair_props.2)]
      simp
    rw [Finset.sum_congr rfl hinner, hsum_powerset_empty AB.1 _ (hkill AB.1 hpair_props.1)]
    simp
  have hPL_eq : PL_corr C P lam v = (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist := by
    unfold PL_corr cssMult
    rw [mul_comm ((leadBoundaryPairs C P C.barLClass).card : ℝ) v, mul_assoc v]
    congr 1
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun AB hAB => ?_
    -- For `(A, B) ∈ leadBoundaryPairs barLClass`, `|A \ B| + |B \ A| = |A ∆ B| ≤ m` (in fact `= m` since `|A ∩ B| = 1`)
    have hsd_le : (AB.1 \ AB.2).card ≤ C.halfDist ∧ (AB.2 \ AB.1).card ≤ C.halfDist := by
      simp only [leadBoundaryPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
      have hcard_u := hAB.2.2.1
      have hA_ne : AB.1 ≠ ∅ := by
        intro h0
        have hS1_ne : C.syndrome P.S₁ ≠ fun _ => false := by
          intro hz
          have hst : P.S₁ ∈ C.stabX := C.mem_stabX_of_inKer_of_card_lt
            ((C.inKer_iff_syndrome_zero _).mpr hz) (by rw [P.card_S₁]; omega)
          have hL' : symmDiff C.minLogical P.S₁ = P.S₂ ∪ P.R := by
            have hdj : Disjoint P.S₁ (P.S₂ ∪ P.R) := Finset.disjoint_union_right.mpr ⟨P.disj_12, P.disj_1R⟩
            rw [← P.union_eq, Finset.union_assoc, ← symmDiff_eq_union_of_disjoint hdj]
            ext x; simp only [Finset.mem_symmDiff]; tauto
          have hker' : C.inKer (P.S₂ ∪ P.R) := by
            rw [← hL']; exact C.inKer_symmDiff C.minLogical_inKer (C.stabX_subset_ker _ hst)
          have hnot' : P.S₂ ∪ P.R ∉ C.stabX := by
            intro hm
            have hc : symmDiff (P.S₂ ∪ P.R) P.S₁ = C.minLogical := by
              rw [← hL']; ext x; simp only [Finset.mem_symmDiff]; tauto
            exact C.minLogical_not_mem_stabX (hc ▸ C.symmDiff_mem_stabX _ hm _ hst)
          have hd := C.dist_le _ hker' hnot'
          have hc' : (P.S₂ ∪ P.R).card ≤ 1 + C.halfDist := by
            calc (P.S₂ ∪ P.R).card ≤ P.S₂.card + P.R.card := Finset.card_union_le _ _
              _ = 1 + C.halfDist := by rw [P.card_S₂, P.card_R]
          have hm := C.halfDist_pos; omega
        rw [h0] at hAB
        exact hS1_ne (hAB.1.symm.trans ((C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty))
      have hB_ne : AB.2 ≠ ∅ := by
        intro h0
        have hS2_ne : C.syndrome P.S₂ ≠ fun _ => false := fun hz =>
          C.no_weight_one_ker ((C.inKer_iff_syndrome_zero _).mpr hz) P.card_S₂
        rw [h0] at hAB
        exact hS2_ne (hAB.2.1.symm.trans ((C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty))
      have h1 : (AB.1 \ AB.2).card + AB.2.card = (AB.1 ∪ AB.2).card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
      have h2 : (AB.2 \ AB.1).card + AB.1.card = (AB.1 ∪ AB.2).card := by
        rw [Finset.union_comm, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
      have hA_pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA_ne)
      have hB_pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB_ne)
      omega
    have hkill : ∀ S : Finset (Fin n), S.card ≤ C.halfDist → ∀ s ∈ S.powerset, s ≠ ∅ → lam s = 0 := by
      intro S hS s hs hne
      apply hlam_eq_zero s hne
      rcases hcase with hweak | hm1
      · exact Or.inr hweak
      · left; have := Finset.card_le_card (Finset.mem_powerset.mp hs); omega
    have hinner : ∀ s₁ ∈ (AB.1 \ AB.2).powerset,
        (∑ s₂ ∈ (AB.2 \ AB.1).powerset, lam s₁ * lam s₂ * (1 - v) ^ (C.halfDist - s₁.card - s₂.card)) =
        lam s₁ * (1 - v) ^ (C.halfDist - s₁.card) := by
      intro s₁ _
      have hrew : ∀ s₂, lam s₁ * lam s₂ * (1 - v) ^ (C.halfDist - s₁.card - s₂.card) =
          lam s₂ * (lam s₁ * (1 - v) ^ (C.halfDist - s₁.card - s₂.card)) := fun _ => by ring
      simp_rw [hrew]
      rw [hsum_powerset_empty (AB.2 \ AB.1) _ (hkill _ hsd_le.2)]
      simp
    rw [Finset.sum_congr rfl hinner, hsum_powerset_empty (AB.1 \ AB.2) _ (hkill _ hsd_le.1)]
    simp
  have hQ_eq : Q_ro_corr C P K lam v = Q_ro C P K v := by
    unfold Q_ro_corr Q_ro
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hw : trajWeight Z = C.halfDist := (Finset.mem_filter.mp hZ).2.2.1
    rw [Finset.sum_eq_single (fun _ : Fin (K + 1) => (∅ : Finset (Fin n)))]
    · simp [hlam0, bdCount]
    · intro ζ hζ hne
      have hex : ∃ t : Fin (K + 1), ζ t ≠ ∅ := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨t, htne⟩
      have hsub : ζ t ⊆ roundSupp Z t := (Finset.mem_filter.mp hζ).2 t
      have hcard_le : (ζ t).card ≤ C.halfDist := by
        have h1 : (roundSupp Z t).card ≤ trajWeight Z := by
          unfold trajWeight
          by_cases ht0 : t = 0
          · subst ht0; exact le_trans (Finset.card_le_card Finset.subset_union_left) (Nat.le_add_right _ _)
          · by_cases htL : t = Fin.last K
            · subst htL; exact le_trans (Finset.card_le_card Finset.subset_union_right) (Nat.le_add_right _ _)
            · exact le_trans (Finset.single_le_sum (f := fun τ => (roundSupp Z τ).card)
                (fun _ _ => Nat.zero_le _) (by simp [interiorRounds, ht0, htL])) (Nat.le_add_left _ _)
        exact le_trans (Finset.card_le_card hsub) (hw ▸ h1)
      have hlam_zero : lam (ζ t) = 0 := by
        apply hlam_eq_zero (ζ t) htne
        rcases hcase with hweak | hm1
        · exact Or.inr hweak
        · left; omega
      have hprod0 : ∏ τ : Fin (K + 1), lam (ζ τ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) hlam_zero
      rw [hprod0, zero_mul]
    · intro h; exfalso; apply h; simp
  exact ⟨hP0_eq, hPL_eq, hQ_eq⟩

/-! ### 4. Theorem S8(iii) for `d_X = 5` (`λ_R > 0`) and exact `Rep [[5,1,5]]` invariance -/

/-- **Theorem S8(iii) — Distance-five (`d_X = 5`) survival under arbitrarily large pair rates**:
for EVERY admissible `d_X = 5` (`C.halfDist = 2`) CSS code with `λ_∅ = 1`, `λ_s = 0` for `|s| ≠ 2`
(`s ≠ ∅`), nonnegative pair amplitudes `λ_s ≥ 0`, and `λ_R > 0`:
- `P_0(0; λ) ≥ N_0 ≥ 1 > 0` and `P_L(0; λ) = 0`,
- `P_0(1; λ) = 0` (every term in `P_0` retains at least one factor `(1 - v)`), and
- `P_L(1; λ) ≥ λ_R > 0` (from the canonical boundary pair `(S₂ ∪ R, S₂)` with `A \ B = R`).
Hence the limiting margin changes sign on `(0, 1)` and stays strictly positive near `v = 1` for
**arbitrarily large** pair rates! -/
theorem theorem_S8_d5_lambdaR_survival (hm2 : C.halfDist = 2)
    {lam : Finset (Fin n) → ℝ} (hlam0 : lam ∅ = 1) (hlam_nn : ∀ s, 0 ≤ lam s)
    (hlam1 : ∀ s : Finset (Fin n), s.card = 1 → lam s = 0)
    (hlam3 : ∀ s : Finset (Fin n), 3 ≤ s.card → lam s = 0)
    (hlamR : 0 < lam P.R) :
    (1 : ℝ) ≤ P0_corr C P lam 0 ∧
    PL_corr C P lam 0 = 0 ∧
    P0_corr C P lam 1 = 0 ∧
    lam P.R ≤ PL_corr C P lam 1 ∧
    (∃ v0 ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo v0 1, P0_corr C P lam v < PL_corr C P lam v) := by
  have hP0_0 : (1 : ℝ) ≤ P0_corr C P lam 0 := by
    unfold P0_corr
    have hmem : (P.S₁, P.S₂) ∈ leadBoundaryPairs C P C.zeroClass := by
      simp only [leadBoundaryPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hu : (P.S₁ ∪ P.S₂).card = C.halfDist + 1 := by
        rw [Finset.card_union_of_disjoint P.disj_12, P.card_S₁, P.card_S₂]
      have hsd : symmDiff (symmDiff P.S₁ P.S₂) (P.S₁ ∪ P.S₂) = ∅ := by
        rw [symmDiff_eq_union_of_disjoint P.disj_12, symmDiff_self_empty]
      refine ⟨hu, ⟨by rw [hsd]; exact C.inKer_empty, ?_⟩⟩
      rw [C.classOf_eq_zeroClass_iff, hsd]; exact C.empty_mem_stabX
    have hinner : (1 : ℝ) ≤ ∑ s₁ ∈ P.S₁.powerset, ∑ s₂ ∈ P.S₂.powerset,
        lam s₁ * lam s₂ * (1 - (0 : ℝ)) ^ (C.halfDist + 1 - s₁.card - s₂.card) := by
      have h2 : (1 : ℝ) ≤ ∑ s₂ ∈ P.S₂.powerset,
          lam ∅ * lam s₂ * (1 - (0 : ℝ)) ^ (C.halfDist + 1 - (∅ : Finset (Fin n)).card - s₂.card) := by
        have hpt : lam ∅ * lam ∅ * (1 - (0 : ℝ)) ^ (C.halfDist + 1 - (∅ : Finset (Fin n)).card -
            (∅ : Finset (Fin n)).card) = 1 := by simp [hlam0]
        refine le_trans (le_of_eq hpt.symm) ?_
        exact Finset.single_le_sum
          (f := fun s₂ => lam ∅ * lam s₂ * (1 - (0 : ℝ)) ^ (C.halfDist + 1 - (∅ : Finset (Fin n)).card - s₂.card))
          (fun s₂ _ => mul_nonneg (mul_nonneg (hlam_nn ∅) (hlam_nn s₂)) (pow_nonneg (by norm_num) _))
          (Finset.empty_mem_powerset _)
      exact le_trans h2 (Finset.single_le_sum
        (f := fun s₁ => ∑ s₂ ∈ P.S₂.powerset,
          lam s₁ * lam s₂ * (1 - (0 : ℝ)) ^ (C.halfDist + 1 - s₁.card - s₂.card))
        (fun s₁ _ => Finset.sum_nonneg fun s₂ _ =>
          mul_nonneg (mul_nonneg (hlam_nn s₁) (hlam_nn s₂)) (pow_nonneg (by norm_num) _))
        (Finset.empty_mem_powerset _))
    exact le_trans hinner (Finset.single_le_sum
      (f := fun AB => ∑ s₁ ∈ AB.1.powerset, ∑ s₂ ∈ AB.2.powerset,
        lam s₁ * lam s₂ * (1 - (0 : ℝ)) ^ (C.halfDist + 1 - s₁.card - s₂.card))
      (fun AB _ => Finset.sum_nonneg fun s₁ _ => Finset.sum_nonneg fun s₂ _ =>
        mul_nonneg (mul_nonneg (hlam_nn s₁) (hlam_nn s₂)) (pow_nonneg (by norm_num) _)) hmem)
  have hPL_0 : PL_corr C P lam 0 = 0 := by simp [PL_corr]
  have hP0_1 : P0_corr C P lam 1 = 0 := by
    unfold P0_corr
    refine Finset.sum_eq_zero fun AB hAB => Finset.sum_eq_zero fun s₁ hs₁ => Finset.sum_eq_zero fun s₂ hs₂ => ?_
    simp only [leadBoundaryPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
    -- Every `(A, B) ∈ leadBoundaryPairs zeroClass` has `|A| + |B| = 3` with `|A| ≥ 1, |B| ≥ 1`,
    -- so `|s₁| + |s₂| ≤ 3`; if `|s₁| + |s₂| = 3`, then one of `s₁, s₂` has card `1` or `3`, making `lam = 0`!
    by_cases hsum3 : C.halfDist + 1 - s₁.card - s₂.card = 0
    · by_cases hs1_1 : s₁.card = 1
      · rw [hlam1 s₁ hs1_1, zero_mul, zero_mul]
      · by_cases hs2_1 : s₂.card = 1
        · rw [hlam1 s₂ hs2_1, mul_zero, zero_mul]
        · by_cases hs1_3 : 3 ≤ s₁.card
          · rw [hlam3 s₁ hs1_3, zero_mul, zero_mul]
          · by_cases hs2_3 : 3 ≤ s₂.card
            · rw [hlam3 s₂ hs2_3, mul_zero, zero_mul]
            · -- Then `s₁.card ∈ {0, 2}` and `s₂.card ∈ {0, 2}` with `s₁.card + s₂.card ≥ 3` ⇒ `s₁.card = 2 ∧ s₂.card = 2`!
              -- Impossible since `s₁ ⊆ AB.1, s₂ ⊆ AB.2` and `AB.1.card + AB.2.card = 3` (since `AB.1 ∩ AB.2 = ∅`)!
              have hdisj : Disjoint AB.1 AB.2 := by
                -- `AB.1 ∩ AB.2 = ∅` from class `0`
                have h0_stab : symmDiff (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂) ∈ C.stabX := by
                  obtain ⟨hker, hcls⟩ := hAB.2.2.2
                  exact (C.classOf_eq_zeroClass_iff hker).mp hcls
                have hER_ker : C.inKer (symmDiff (symmDiff AB.1 AB.2) P.R) := by
                  have hL := WitnessPartition_symmDiff_12_R C P
                  have heq : symmDiff (symmDiff AB.1 AB.2) P.R =
                      symmDiff (symmDiff (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂)) C.minLogical := by
                    rw [← hL, ← symmDiff_assoc, symmDiff_symmDiff_cancel_right]
                  rw [heq]; exact C.inKer_symmDiff (C.stabX_subset_ker _ h0_stab) C.minLogical_inKer
                have hER_not : symmDiff (symmDiff AB.1 AB.2) P.R ∉ C.stabX := by
                  intro hm
                  have hL := WitnessPartition_symmDiff_12_R C P
                  have heq : symmDiff (symmDiff (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂))
                      (symmDiff (symmDiff AB.1 AB.2) P.R) = C.minLogical := by
                    rw [← hL, symmDiff_comm (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂), symmDiff_assoc,
                      symmDiff_symmDiff_cancel_left]
                  exact C.minLogical_not_mem_stabX (heq ▸ C.symmDiff_mem_stabX _ h0_stab _ hm)
                have hd := C.dist_le _ hER_ker hER_not
                have hle := card_symmDiff_le_add (symmDiff AB.1 AB.2) P.R
                rw [P.card_R] at hle
                have hu := card_union_eq_symmDiff_add_inter AB.1 AB.2
                have hcu := hAB.2.2.1
                exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
              have hadd : AB.1.card + AB.2.card = C.halfDist + 1 := by
                rw [← Finset.card_union_of_disjoint hdisj, hAB.2.2.1]
              have hc1 := Finset.card_le_card (Finset.mem_powerset.mp hs₁)
              have hc2 := Finset.card_le_card (Finset.mem_powerset.mp hs₂)
              omega
    · rw [sub_self, zero_pow hsum3, mul_zero]
  have hPL_1 : lam P.R ≤ PL_corr C P lam 1 := by
    unfold PL_corr
    rw [one_mul]
    have hmem : (P.S₂ ∪ P.R, P.S₂) ∈ leadBoundaryPairs C P C.barLClass := by
      simp only [leadBoundaryPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsyn1 : C.syndrome (P.S₂ ∪ P.R) = C.syndrome P.S₁ := by
        rw [C.syndrome_eq_iff_symmDiff_inKer]
        have hdj : Disjoint (P.S₂ ∪ P.R) P.S₁ :=
          Finset.disjoint_union_left.mpr ⟨P.disj_12.symm, P.disj_1R.symm⟩
        rw [symmDiff_eq_union_of_disjoint hdj, Finset.union_comm, ← Finset.union_assoc, P.union_eq]
        exact C.minLogical_inKer
      have hu : ((P.S₂ ∪ P.R) ∪ P.S₂).card = C.halfDist + 1 := by
        have : (P.S₂ ∪ P.R) ∪ P.S₂ = P.S₂ ∪ P.R := by ext x; simp; tauto
        rw [this, Finset.card_union_of_disjoint P.disj_2R, P.card_S₂, P.card_R]; omega
      refine ⟨hsyn1, hu, ?_⟩
      have hsd : symmDiff (P.S₂ ∪ P.R) P.S₂ = P.R := by
        rw [← symmDiff_eq_union_of_disjoint P.disj_2R, symmDiff_comm P.S₂ P.R, symmDiff_symmDiff_cancel_right]
      rw [hsd]
      exact weightMSupports_class_barL C P (R_mem_weightMSupports C P)
    have hR_in : P.R ∈ ((P.S₂ ∪ P.R) \ P.S₂).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_union_right _ hx, Finset.disjoint_right.mp P.disj_2R hx⟩
    have hpt : lam P.R * lam ∅ * (1 - (1 : ℝ)) ^ (C.halfDist - P.R.card - (∅ : Finset (Fin n)).card) = lam P.R := by
      rw [hlam0, P.card_R]; simp
    have h1 : lam P.R ≤ ∑ s₂ ∈ (P.S₂ \ (P.S₂ ∪ P.R)).powerset,
        lam P.R * lam s₂ * (1 - (1 : ℝ)) ^ (C.halfDist - P.R.card - s₂.card) := by
      refine le_trans (le_of_eq hpt.symm) ?_
      exact Finset.single_le_sum
        (f := fun s₂ => lam P.R * lam s₂ * (1 - (1 : ℝ)) ^ (C.halfDist - P.R.card - s₂.card))
        (fun s₂ _ => mul_nonneg (mul_nonneg (hlam_nn P.R) (hlam_nn s₂)) (pow_nonneg (by norm_num) _))
        (Finset.empty_mem_powerset _)
    have h2 : lam P.R ≤ ∑ s₁ ∈ ((P.S₂ ∪ P.R) \ P.S₂).powerset, ∑ s₂ ∈ (P.S₂ \ (P.S₂ ∪ P.R)).powerset,
        lam s₁ * lam s₂ * (1 - (1 : ℝ)) ^ (C.halfDist - s₁.card - s₂.card) :=
      le_trans h1 (Finset.single_le_sum
        (f := fun s₁ => ∑ s₂ ∈ (P.S₂ \ (P.S₂ ∪ P.R)).powerset,
          lam s₁ * lam s₂ * (1 - (1 : ℝ)) ^ (C.halfDist - s₁.card - s₂.card))
        (fun s₁ _ => Finset.sum_nonneg fun s₂ _ =>
          mul_nonneg (mul_nonneg (hlam_nn s₁) (hlam_nn s₂)) (pow_nonneg (by norm_num) _)) hR_in)
    exact le_trans h2 (Finset.single_le_sum
      (f := fun AB => ∑ s₁ ∈ (AB.1 \ AB.2).powerset, ∑ s₂ ∈ (AB.2 \ AB.1).powerset,
        lam s₁ * lam s₂ * (1 - (1 : ℝ)) ^ (C.halfDist - s₁.card - s₂.card))
      (fun AB _ => Finset.sum_nonneg fun s₁ _ => Finset.sum_nonneg fun s₂ _ =>
        mul_nonneg (mul_nonneg (hlam_nn s₁) (hlam_nn s₂)) (pow_nonneg (by norm_num) _)) hmem)
  have hcont : Continuous (fun v => PL_corr C P lam v - P0_corr C P lam v) := by
    unfold PL_corr P0_corr
    exact (continuous_id.mul (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => by fun_prop)).sub
      (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_finsetSum _ fun _ _ => by fun_prop)
  have hF1 : 0 < PL_corr C P lam 1 - P0_corr C P lam 1 := by linarith
  have hnhds := hcont.continuousAt.eventually (lt_mem_nhds hF1)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  let v0 : ℝ := max (1 / 2) (1 - δ / 2)
  refine ⟨hP0_0, hPL_0, hP0_1, hPL_1, v0, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩, ?_⟩
  intro v hv
  have hpos := hδ (y := v) (by
    rw [Real.dist_eq, abs_of_neg (by linarith [hv.2])]
    have : 1 - δ / 2 < v := lt_of_le_of_lt (le_max_right _ _) hv.1
    linarith)
  linarith

/-! ### 5. Full combined Theorem S8 (finite-support background `p_s = λ_s p^{|s|}` + noisy readout) -/

/-- Finite-support spatially correlated per-round background distribution `p_s = λ_s p^{|s|}`
(`s ≠ ∅`), `p_∅ = 1 - ∑_{s ≠ ∅} λ_s p^{|s|}` (Eq. (S53)). -/
def bgStepProb {n : ℕ} (lam : Finset (Fin n) → ℝ) (p : ℝ) (s : Finset (Fin n)) : ℝ :=
  if s = ∅ then 1 - ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p ^ s'.card
  else lam s * p ^ s.card

lemma sum_bgStepProb_eq_one {n : ℕ} (lam : Finset (Fin n) → ℝ) (p : ℝ) :
    ∑ s : Finset (Fin n), bgStepProb lam p s = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have h1 : bgStepProb lam p ∅ =
      1 - ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p ^ s'.card := by
    simp [bgStepProb]
  have h2 : ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, bgStepProb lam p s =
      ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p ^ s'.card :=
    Finset.sum_congr rfl fun s hs => by simp [bgStepProb, (Finset.mem_erase.mp hs).1]
  rw [h1, h2]; ring

lemma bgStepProb_nonneg {n : ℕ} {lam : Finset (Fin n) → ℝ} {p : ℝ}
    (hlam_nn : ∀ s, 0 ≤ lam s) (hp0 : 0 ≤ p)
    (hsum1 : ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p ^ s'.card ≤ 1)
    (s : Finset (Fin n)) :
    0 ≤ bgStepProb lam p s := by
  unfold bgStepProb
  split_ifs
  · linarith only [hsum1]
  · exact mul_nonneg (hlam_nn s) (pow_nonneg hp0 _)

lemma bgSeqProb_exact {n T : ℕ} {lam : Finset (Fin n) → ℝ} (hlam0 : lam ∅ = 1) (p : ℝ)
    (ζ : Fin T → Finset (Fin n)) :
    bgSeqProb (bgStepProb lam p) ζ =
      (bgStepProb lam p ∅) ^ (Finset.univ.filter fun t : Fin T => ζ t = ∅).card *
      (∏ t : Fin T, lam (ζ t)) * p ^ bgWeight ζ := by
  unfold bgSeqProb bgWeight
  have hpt : ∀ t : Fin T, bgStepProb lam p (ζ t) =
      (if ζ t = ∅ then bgStepProb lam p ∅ else 1) * (lam (ζ t) * p ^ (ζ t).card) := by
    intro t
    by_cases h : ζ t = ∅
    · simp [bgStepProb, h, hlam0]
    · simp [bgStepProb, h]
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, one_pow,
    mul_one, Finset.prod_pow_eq_pow_sum]
  ring

lemma totalTraj_involutive {n T : ℕ} (Z : Fin n → Fin T → Bool) (ζ : Fin T → Finset (Fin n)) :
    totalTraj (totalTraj Z ζ) ζ = Z := by
  funext q t; simp [totalTraj]

lemma bgSeqProb_le_pow {n T : ℕ} {lam : Finset (Fin n) → ℝ} {p : ℝ}
    (hlam_nn : ∀ s, 0 ≤ lam s) (hp0 : 0 ≤ p)
    (hsum1 : ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p ^ s'.card ≤ 1)
    (ζ : Fin T → Finset (Fin n)) :
    bgSeqProb (bgStepProb lam p) ζ ≤
      (max 1 (∑ s : Finset (Fin n), lam s)) ^ T * p ^ bgWeight ζ := by
  set M := max 1 (∑ s : Finset (Fin n), lam s)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hpt : ∀ t : Fin T, bgStepProb lam p (ζ t) ≤ M * p ^ (ζ t).card := by
    intro t
    by_cases h : ζ t = ∅
    · rw [h, Finset.card_empty, pow_zero, mul_one]
      have hle1 : bgStepProb lam p ∅ ≤ 1 := by
        unfold bgStepProb; rw [if_pos rfl]
        have hnn : 0 ≤ ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p ^ s'.card :=
          Finset.sum_nonneg fun s' _ => mul_nonneg (hlam_nn s') (pow_nonneg hp0 _)
        linarith only [hnn]
      exact le_trans hle1 hM1
    · unfold bgStepProb; rw [if_neg h]
      have hlam_le : lam (ζ t) ≤ M :=
        le_trans (Finset.single_le_sum (fun s _ => hlam_nn s) (Finset.mem_univ (ζ t))) (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hlam_le (pow_nonneg hp0 _)
  unfold bgSeqProb bgWeight
  calc ∏ t : Fin T, bgStepProb lam p (ζ t)
      ≤ ∏ t : Fin T, (M * p ^ (ζ t).card) :=
        Finset.prod_le_prod (fun t _ => bgStepProb_nonneg hlam_nn hp0 hsum1 (ζ t)) (fun t _ => hpt t)
    _ = M ^ T * p ^ ∑ t : Fin T, (ζ t).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]

/-- Uniform terminal Bayes-risk upper bound under simultaneous renewal faults `(p, v)`,
intermediate readout flips `q`, and spatially correlated background `bgStepProb lam p`. -/
theorem combined_bayesRisk_le_union {K : ℕ} (hK : 2 ≤ K) {lam : Finset (Fin n) → ℝ}
    {p v q : ℝ} (hlam_nn : ∀ s, 0 ≤ lam s)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpK : ((K : ℝ) + 1) * p ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsum1 : ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p ^ s'.card ≤ 1) :
    let M_lam : ℝ := max 1 (∑ s : Finset (Fin n), lam s)
    let B_corr : ℝ := (Nat.choose n (C.halfDist + 1) : ℝ) * (2 : ℝ) ^ (C.halfDist + 1) *
      ((K : ℝ) + 1) ^ (C.halfDist + 1) * (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) *
      M_lam ^ (K + 1)
    bayesRisk (combinedJointMass C P K p v q (bgStepProb lam p)) ≤ B_corr * p ^ (C.halfDist + 1) := by
  dsimp only
  set M_lam : ℝ := max 1 (∑ s : Finset (Fin n), lam s)
  let δTerm := deterministicDecoder (termMWDecoderFun C P K)
  refine le_trans (bayesRisk_le_risk _ δTerm) ?_
  have hbg_nn := bgStepProb_nonneg hlam_nn hp0 hsum1
  -- Sum out `y` keeping `Finset.univ` sums (zero `Finset.filter` unification overhead!)
  have hrisk_le : risk (combinedJointMass C P K p v q (bgStepProb lam p)) δTerm ≤
      ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
        if C.halfDist + 1 ≤ (terminalErr (totalTraj Zζ.1 Zζ.2)).card then
          multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2
        else 0 := by
    unfold risk combinedJointMass δTerm deterministicDecoder
    have hinner : ∀ y : Fin (K + 1) → Fin r → Bool,
        ∑ ℓ : C.LogicalClass,
          (∑ Zζ ∈ Finset.univ.filter (fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
              C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = y (Fin.last K) ∧
              cssTrajClass C (noisyRefCorr C P K y) (totalTraj Zζ.1 Zζ.2) = some ℓ),
            multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 *
              noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y) *
          (1 - if ℓ = termMWDecoderFun C P K y then (1 : ℝ) else 0) ≤
        ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
          if C.halfDist + 1 ≤ (terminalErr (totalTraj Zζ.1 Zζ.2)).card then
            multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 *
              noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y
          else 0 := by
      intro y
      simp_rw [Finset.sum_filter, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun Zζ _ => ?_
      have hw_nn : 0 ≤ multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 *
          noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y :=
        mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Zζ.1)
          (Finset.prod_nonneg fun _ _ => hbg_nn _)) (noisyReadoutProb_nonneg hq0 hq1 _ _)
      by_cases hsyn : C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = y (Fin.last K)
      · cases hcls : cssTrajClass C (noisyRefCorr C P K y) (totalTraj Zζ.1 Zζ.2) with
        | none =>
          rw [Finset.sum_eq_zero fun ℓ _ => by simp]
          split_ifs <;> linarith only [hw_nn]
        | some ℓ₀ =>
          rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ ℓ₀) h)]
          rw [if_pos ⟨hsyn, rfl⟩]
          by_cases hhi : C.halfDist + 1 ≤ (terminalErr (totalTraj Zζ.1 Zζ.2)).card
          · rw [if_pos hhi]; split_ifs <;> linarith only [hw_nn]
          · rw [if_neg hhi]
            have heq := Option.some.inj (hcls.symm.trans (termMWDecoderFun_correct_of_low_weight C P hsyn (by omega)))
            simp [heq]
      · rw [Finset.sum_eq_zero fun ℓ _ => by simp [hsyn]]
        split_ifs <;> linarith only [hw_nn]
    calc _ ≤ ∑ y : Fin (K + 1) → Fin r → Bool,
            ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
              if C.halfDist + 1 ≤ (terminalErr (totalTraj Zζ.1 Zζ.2)).card then
                multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 *
                  noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y
              else 0 := Finset.sum_le_sum fun y _ => hinner y
      _ = ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
            ∑ y : Fin (K + 1) → Fin r → Bool,
              if C.halfDist + 1 ≤ (terminalErr (totalTraj Zζ.1 Zζ.2)).card then
                multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 *
                  noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y
              else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun Zζ _ => ?_
          by_cases hhi : C.halfDist + 1 ≤ (terminalErr (totalTraj Zζ.1 Zζ.2)).card
          · simp only [if_pos hhi, ← Finset.mul_sum, sum_noisyReadoutProb_eq_one, mul_one]
          · simp only [if_neg hhi, Finset.sum_const_zero]
  -- Cover `{(terminalErr (totalTraj Z ζ)).card ≥ m + 1}` by `(S ∈ powersetCard (m + 1), S₁ ⊆ S)`
  -- where every `i ∈ S₁` has `Z i ≠ 0` and every `i ∈ S \ S₁` has `∃ t, i ∈ ζ t`!
  have hpart_bound : ∀ (S : Finset (Fin n)), S.card = C.halfDist + 1 →
      ∀ S₁ ∈ S.powerset,
      (∑ Zζ ∈ Finset.univ.filter (fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
          (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t)),
        multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2) ≤
      ((K : ℝ) + 1) ^ (C.halfDist + 1) * (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) *
        M_lam ^ (K + 1) * p ^ (C.halfDist + 1) := by
    intro S hScard S₁ hS₁
    have hS₁_sub : S₁ ⊆ S := Finset.mem_powerset.mp hS₁
    have hprod_filt :
        (Finset.univ.filter fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
          (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t)) =
        (Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool => ∀ i ∈ S₁, Z i ≠ fun _ => false) ×ˢ
        (Finset.univ.filter fun ζ : Fin (K + 1) → Finset (Fin n) => ∀ i ∈ S \ S₁, ∃ t, i ∈ ζ t) := by
      ext ⟨Z, ζ⟩; simp
    rw [hprod_filt, Finset.sum_product, ← Finset.sum_mul_sum]
    have h1 := sum_multiWordProb_all_active_le hK hp0 hpK hv0 hv1 S₁
    have h2 : ∑ ζ ∈ Finset.univ.filter (fun ζ : Fin (K + 1) → Finset (Fin n) => ∀ i ∈ S \ S₁, ∃ t, i ∈ ζ t),
        bgSeqProb (bgStepProb lam p) ζ ≤
        (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) * M_lam ^ (K + 1) * p ^ (S \ S₁).card := by
      calc _ ≤ ∑ _ζ ∈ Finset.univ.filter (fun ζ : Fin (K + 1) → Finset (Fin n) => ∀ i ∈ S \ S₁, ∃ t, i ∈ ζ t),
            M_lam ^ (K + 1) * p ^ (S \ S₁).card := by
            refine Finset.sum_le_sum fun ζ hζ => ?_
            have hcov : S \ S₁ ⊆ Finset.univ.biUnion ζ := by
              intro i hi; obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hζ).2 i hi
              exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩
            have hge : (S \ S₁).card ≤ bgWeight ζ :=
              le_trans (Finset.card_le_card hcov) (by unfold bgWeight; exact Finset.card_biUnion_le)
            exact le_trans (bgSeqProb_le_pow hlam_nn hp0 hsum1 ζ)
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hge)
                (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
        _ = ((Finset.univ.filter fun ζ : Fin (K + 1) → Finset (Fin n) => ∀ i ∈ S \ S₁, ∃ t, i ∈ ζ t).card : ℝ) *
              (M_lam ^ (K + 1) * p ^ (S \ S₁).card) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) * (M_lam ^ (K + 1) * p ^ (S \ S₁).card) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
              (pow_nonneg hp0 _))
            exact_mod_cast Finset.card_le_univ _
        _ = _ := by ring
    have h1_nn : 0 ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool => ∀ i ∈ S₁, Z i ≠ fun _ => false),
        multiWordProb p (cssDeadTimeRet K v) Z :=
      Finset.sum_nonneg fun Z _ => multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Z
    have h2_nn : 0 ≤ ∑ ζ ∈ Finset.univ.filter (fun ζ : Fin (K + 1) → Finset (Fin n) => ∀ i ∈ S \ S₁, ∃ t, i ∈ ζ t),
        bgSeqProb (bgStepProb lam p) ζ :=
      Finset.sum_nonneg fun ζ _ => Finset.prod_nonneg fun _ _ => hbg_nn _
    have hmul := mul_le_mul h1 h2 h2_nn (pow_nonneg (by positivity) _)
    have hK_pow : ((K : ℝ) + 1) ^ S₁.card ≤ ((K : ℝ) + 1) ^ (C.halfDist + 1) := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
      exact pow_le_pow_right₀ hK1 (hScard ▸ Finset.card_le_card hS₁_sub)
    have hcard_sum : S₁.card + (S \ S₁).card = C.halfDist + 1 := by
      rw [Finset.card_sdiff_of_subset hS₁_sub]
      have := Finset.card_le_card hS₁_sub; omega
    have hrew : (((K : ℝ) + 1) * p) ^ S₁.card *
        ((Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) * M_lam ^ (K + 1) * p ^ (S \ S₁).card) =
        ((K : ℝ) + 1) ^ S₁.card * (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) *
          M_lam ^ (K + 1) * p ^ (C.halfDist + 1) := by
      rw [mul_pow, ← hcard_sum, pow_add]; ring
    rw [hrew] at hmul
    refine le_trans hmul ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_pow
      (Nat.cast_nonneg _)) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) (pow_nonneg hp0 _)
  -- Union bound over `(S, S₁)` directly on `Finset.univ` (zero `biUnion` overhead!)
  have hcover_sum :
      (∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
        if C.halfDist + 1 ≤ (terminalErr (totalTraj Zζ.1 Zζ.2)).card then
          multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2
        else 0) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1),
        ∑ S₁ ∈ S.powerset,
          ∑ Zζ ∈ Finset.univ.filter (fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
              (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t)),
            multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 := by
    simp_rw [Finset.sum_filter]
    have hswap :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1),
          ∑ S₁ ∈ S.powerset,
            ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
              if (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t) then
                multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2
              else 0) =
        ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1),
            ∑ S₁ ∈ S.powerset,
              if (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t) then
                multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2
              else 0 := by
      have h1 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1),
          (∑ S₁ ∈ S.powerset,
            ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
              if (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t) then
                multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2
              else 0) =
          ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
            ∑ S₁ ∈ S.powerset,
              if (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t) then
                multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2
              else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_le_sum fun Zζ _ => ?_
    have hw_nn : 0 ≤ multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 :=
      mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Zζ.1)
        (Finset.prod_nonneg fun _ _ => hbg_nn _)
    by_cases hhi : C.halfDist + 1 ≤ (terminalErr (totalTraj Zζ.1 Zζ.2)).card
    · rw [if_pos hhi]
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hhi
      let S₁ : Finset (Fin n) := S.filter fun i => Zζ.1 i ≠ fun _ => false
      have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
      have hS₁mem : S₁ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have hcond : (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t) := by
        refine ⟨fun i hi => (Finset.mem_filter.mp hi).2, fun i hi => ?_⟩
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hi_not : i ∉ S₁ := (Finset.mem_sdiff.mp hi).2
        have hZ0 : Zζ.1 i = fun _ => false := by
          by_contra hne; exact hi_not (Finset.mem_filter.mpr ⟨hiS, hne⟩)
        have hiT : i ∈ terminalErr (totalTraj Zζ.1 Zζ.2) := hSsub hiS
        simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hiT
        have hne : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ roundSupp (totalTraj Zζ.1 Zζ.2) t).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hiT
        rcases hne with ⟨t, ht⟩
        have hit := (Finset.mem_filter.mp ht).2
        rw [roundSupp_totalTraj] at hit
        have hiZ : i ∉ roundSupp Zζ.1 t := by simp [roundSupp, hZ0]
        rcases Finset.mem_symmDiff.mp hit with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact absurd h1 hiZ
        · exact ⟨t, h2⟩
      have h1 : multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 ≤
          ∑ S₁' ∈ S.powerset,
            if (∀ i ∈ S₁', Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁', ∃ t : Fin (K + 1), i ∈ Zζ.2 t) then
              multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 else 0 := by
        refine le_trans (by rw [if_pos hcond] :
            multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 ≤
            if (∀ i ∈ S₁, Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁, ∃ t : Fin (K + 1), i ∈ Zζ.2 t) then
              multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 else 0) ?_
        exact Finset.single_le_sum
          (f := fun S₁' => if (∀ i ∈ S₁', Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S \ S₁', ∃ t : Fin (K + 1), i ∈ Zζ.2 t) then
            multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 else 0)
          (fun _ _ => by dsimp only; split_ifs <;> linarith only [hw_nn]) hS₁mem
      exact le_trans h1 (Finset.single_le_sum
        (f := fun S' => ∑ S₁' ∈ S'.powerset,
          if (∀ i ∈ S₁', Zζ.1 i ≠ fun _ => false) ∧ (∀ i ∈ S' \ S₁', ∃ t : Fin (K + 1), i ∈ Zζ.2 t) then
            multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam p) Zζ.2 else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith only [hw_nn]) hSmem)
    · rw [if_neg hhi]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith only [hw_nn]
  calc risk (combinedJointMass C P K p v q (bgStepProb lam p)) δTerm
      ≤ _ := hrisk_le
    _ ≤ _ := hcover_sum
    _ ≤ ∑ S ∈ Finset.univ.powersetCard (C.halfDist + 1),
          ∑ _S₁ ∈ S.powerset,
            ((K : ℝ) + 1) ^ (C.halfDist + 1) * (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) *
              M_lam ^ (K + 1) * p ^ (C.halfDist + 1) :=
        Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun S₁ hS₁ =>
          hpart_bound S (Finset.mem_powersetCard.mp hS).2 S₁ hS₁
    _ = _ := by
        have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1),
            (∑ _S₁ ∈ S.powerset, ((K : ℝ) + 1) ^ (C.halfDist + 1) *
              (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) * M_lam ^ (K + 1) * p ^ (C.halfDist + 1)) =
            (2 : ℝ) ^ (C.halfDist + 1) * (((K : ℝ) + 1) ^ (C.halfDist + 1) *
              (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) * M_lam ^ (K + 1) * p ^ (C.halfDist + 1)) := by
          intro S hS
          rw [Finset.sum_const, Finset.card_powerset, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
          norm_cast
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Equality-characterization lemma for `deadtime_exclusivity_ineq`:
if `trajWeight (totalTraj Z ζ) = trajWeight Z + bgWeight ζ` and `totalTraj Z ζ` has NO interior
faults, then `Z` and `ζ` have NO interior faults, `ζ 0 ⊆ A_S \ B_S`, `ζ (last K) ⊆ B_S \ A_S`,
`roundSupp Z 0 = A_S \ ζ 0`, and `roundSupp Z (last K) = B_S \ ζ (last K)`. -/
private lemma deadtime_exclusivity_eq_boundary {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} {ζ : Fin (K + 1) → Finset (Fin n)}
    (heq : trajWeight (totalTraj Z ζ) = trajWeight Z + bgWeight ζ)
    (hnoInt : ∀ t ∈ interiorRounds K, roundSupp (totalTraj Z ζ) t = ∅) :
    let A := roundSupp (totalTraj Z ζ) 0
    let B := roundSupp (totalTraj Z ζ) (Fin.last K)
    (∀ t ∈ interiorRounds K, roundSupp Z t = ∅ ∧ ζ t = ∅) ∧
    ζ 0 ⊆ A \ B ∧ ζ (Fin.last K) ⊆ B \ A ∧
    roundSupp Z 0 = A \ ζ 0 ∧ roundSupp Z (Fin.last K) = B \ ζ (Fin.last K) := by
  dsimp only
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hcard_as_sum : ∀ s : Finset (Fin n), s.card = ∑ j : Fin n, if j ∈ s then 1 else 0 := by
    intro s; simp
  let L : Fin n → ℕ := fun j =>
    (if j ∈ roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K) then 1 else 0) +
    ∑ t ∈ interiorRounds K, if j ∈ roundSupp (totalTraj Z ζ) t then 1 else 0
  let R : Fin n → ℕ := fun j =>
    (if j ∈ roundSupp Z 0 ∪ roundSupp Z (Fin.last K) then 1 else 0) +
    (∑ t ∈ interiorRounds K, if j ∈ roundSupp Z t then 1 else 0) +
    ∑ t : Fin (K + 1), if j ∈ ζ t then 1 else 0
  have hbg_split : ∀ j : Fin n, (∑ t : Fin (K + 1), if j ∈ ζ t then 1 else 0) =
      (if j ∈ ζ 0 then 1 else 0) + (if j ∈ ζ (Fin.last K) then 1 else 0) +
      ∑ t ∈ interiorRounds K, if j ∈ ζ t then 1 else 0 := by
    intro j
    have huniv : (Finset.univ : Finset (Fin (K + 1))) =
        insert 0 (insert (Fin.last K) (interiorRounds K)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter,
        true_and, true_iff]; tauto
    have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by simp [interiorRounds, h0ne]
    have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
    rw [huniv, Finset.sum_insert hnot0, Finset.sum_insert hnotL]; omega
  have hle : ∀ j : Fin n, L j ≤ R j := by
    intro j; dsimp only [L, R]; rw [hbg_split j]
    have hint_le : (∑ t ∈ interiorRounds K, if j ∈ roundSupp (totalTraj Z ζ) t then 1 else 0) ≤
        (∑ t ∈ interiorRounds K, if j ∈ roundSupp Z t then 1 else 0) +
        ∑ t ∈ interiorRounds K, if j ∈ ζ t then 1 else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t _ => ?_
      rw [roundSupp_totalTraj]; by_cases h1 : j ∈ roundSupp Z t <;> by_cases h2 : j ∈ ζ t <;>
        simp [Finset.mem_symmDiff, h1, h2]
    have hbd_le : (if j ∈ roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K) then 1 else 0) ≤
        (if j ∈ roundSupp Z 0 ∪ roundSupp Z (Fin.last K) then 1 else 0) +
        (if j ∈ ζ 0 then 1 else 0) + (if j ∈ ζ (Fin.last K) then 1 else 0) := by
      rw [roundSupp_totalTraj, roundSupp_totalTraj]
      by_cases hA : j ∈ roundSupp Z 0 <;> by_cases hB : j ∈ roundSupp Z (Fin.last K) <;>
        by_cases hζ0 : j ∈ ζ 0 <;> by_cases hζL : j ∈ ζ (Fin.last K) <;>
        simp [Finset.mem_union, Finset.mem_symmDiff, hA, hB, hζ0, hζL]
    omega
  have hsum_eq : ∑ j : Fin n, L j = ∑ j : Fin n, R j := by
    have hL : trajWeight (totalTraj Z ζ) = ∑ j : Fin n, L j := by
      unfold trajWeight; dsimp only [L]
      rw [Finset.sum_add_distrib, ← hcard_as_sum]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hcard_as_sum _
    have hR : trajWeight Z + bgWeight ζ = ∑ j : Fin n, R j := by
      unfold trajWeight bgWeight; dsimp only [R]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hcard_as_sum]
      congr 1; congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hcard_as_sum _
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hcard_as_sum _
    rw [← hL, ← hR, heq]
  have hj_eq : ∀ j : Fin n, L j = R j := by
    intro j
    by_contra hne
    have hlt : L j < R j := lt_of_le_of_ne (hle j) hne
    have hsum_lt := Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
    omega
  have hpoint : ∀ j : Fin n,
      (∀ t ∈ interiorRounds K, j ∉ roundSupp Z t ∧ j ∉ ζ t) ∧
      (j ∈ ζ 0 → j ∉ roundSupp Z 0 ∧ j ∉ roundSupp Z (Fin.last K) ∧ j ∉ ζ (Fin.last K)) ∧
      (j ∈ ζ (Fin.last K) → j ∉ roundSupp Z 0 ∧ j ∉ roundSupp Z (Fin.last K) ∧ j ∉ ζ 0) := by
    intro j
    have he := hj_eq j
    dsimp only [L, R] at he
    rw [hbg_split j] at he
    have hint0 : ∑ t ∈ interiorRounds K, (if j ∈ roundSupp (totalTraj Z ζ) t then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [hnoInt t ht]
    rw [hint0, add_zero] at he
    have hbd_le : (if j ∈ roundSupp (totalTraj Z ζ) 0 ∪ roundSupp (totalTraj Z ζ) (Fin.last K) then 1 else 0) ≤
        (if j ∈ roundSupp Z 0 ∪ roundSupp Z (Fin.last K) then 1 else 0) +
        (if j ∈ ζ 0 then 1 else 0) + (if j ∈ ζ (Fin.last K) then 1 else 0) := by
      rw [roundSupp_totalTraj, roundSupp_totalTraj]
      by_cases hA : j ∈ roundSupp Z 0 <;> by_cases hB : j ∈ roundSupp Z (Fin.last K) <;>
        by_cases hζ0 : j ∈ ζ 0 <;> by_cases hζL : j ∈ ζ (Fin.last K) <;>
        simp [Finset.mem_union, Finset.mem_symmDiff, hA, hB, hζ0, hζL]
    have hZint0 : ∑ t ∈ interiorRounds K, (if j ∈ roundSupp Z t then 1 else 0) = 0 := by omega
    have hζint0 : ∑ t ∈ interiorRounds K, (if j ∈ ζ t then 1 else 0) = 0 := by omega
    refine ⟨fun t ht => ⟨?_, ?_⟩, ?_, ?_⟩
    · intro hmem
      have h1 : (if j ∈ roundSupp Z t then 1 else 0) ≤ ∑ τ ∈ interiorRounds K, if j ∈ roundSupp Z τ then 1 else 0 :=
        Finset.single_le_sum (f := fun τ => if j ∈ roundSupp Z τ then 1 else 0) (fun _ _ => Nat.zero_le _) ht
      rw [if_pos hmem] at h1; omega
    · intro hmem
      have h1 : (if j ∈ ζ t then 1 else 0) ≤ ∑ τ ∈ interiorRounds K, if j ∈ ζ τ then 1 else 0 :=
        Finset.single_le_sum (f := fun τ => if j ∈ ζ τ then 1 else 0) (fun _ _ => Nat.zero_le _) ht
      rw [if_pos hmem] at h1; omega
    · intro hζ0
      rw [roundSupp_totalTraj, roundSupp_totalTraj] at he
      by_cases hA : j ∈ roundSupp Z 0 <;> by_cases hB : j ∈ roundSupp Z (Fin.last K) <;>
        by_cases hζL : j ∈ ζ (Fin.last K) <;>
        simp_all [Finset.mem_union, Finset.mem_symmDiff]
    · intro hζL
      rw [roundSupp_totalTraj, roundSupp_totalTraj] at he
      by_cases hA : j ∈ roundSupp Z 0 <;> by_cases hB : j ∈ roundSupp Z (Fin.last K) <;>
        by_cases hζ0 : j ∈ ζ 0 <;>
        simp_all [Finset.mem_union, Finset.mem_symmDiff]
  refine ⟨fun t ht => ⟨Finset.eq_empty_iff_forall_notMem.mpr fun j => (hpoint j).1 t ht |>.1,
    Finset.eq_empty_iff_forall_notMem.mpr fun j => (hpoint j).1 t ht |>.2⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hp := (hpoint j).2.1 hj
    rw [Finset.mem_sdiff, roundSupp_totalTraj, roundSupp_totalTraj]
    simp [Finset.mem_symmDiff, hj, hp.1, hp.2.1, hp.2.2]
  · intro j hj
    have hp := (hpoint j).2.2 hj
    rw [Finset.mem_sdiff, roundSupp_totalTraj, roundSupp_totalTraj]
    simp [Finset.mem_symmDiff, hj, hp.1, hp.2.1, hp.2.2]
  · ext j; rw [Finset.mem_sdiff, roundSupp_totalTraj]
    by_cases hj : j ∈ ζ 0
    · have hp := (hpoint j).2.1 hj; simp [hj, hp.1]
    · simp [Finset.mem_symmDiff, hj]
  · ext j; rw [Finset.mem_sdiff, roundSupp_totalTraj]
    by_cases hj : j ∈ ζ (Fin.last K)
    · have hp := (hpoint j).2.2 hj; simp [hj, hp.2.1]
    · simp [Finset.mem_symmDiff, hj]

/-- Weight-`m` equality-characterization lemma: if `(terminalErr S).card = trajWeight S` where
`S = totalTraj Z ζ` and `trajWeight S = trajWeight Z + bgWeight ζ`, then `isCSSDeadTimeTraj S`,
`∀ t, ζ t ⊆ roundSupp S t`, and `∀ t, roundSupp Z t = roundSupp S t \ ζ t`. -/
private lemma weightM_combined_decomp {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} {ζ : Fin (K + 1) → Finset (Fin n)}
    (hterm : (terminalErr (totalTraj Z ζ)).card = trajWeight (totalTraj Z ζ))
    (heq : trajWeight (totalTraj Z ζ) = trajWeight Z + bgWeight ζ) :
    isCSSDeadTimeTraj (totalTraj Z ζ) ∧
    (∀ t : Fin (K + 1), ζ t ⊆ roundSupp (totalTraj Z ζ) t) ∧
    (∀ t : Fin (K + 1), roundSupp Z t = roundSupp (totalTraj Z ζ) t \ ζ t) := by
  set S := totalTraj Z ζ
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hcard_as_sum : ∀ s : Finset (Fin n), s.card = ∑ j : Fin n, if j ∈ s then 1 else 0 := by
    intro s; simp
  -- Step 1: every qubit `j` faults in AT MOST ONE round of `S`!
  let T_j : Fin n → ℕ := fun j => if j ∈ terminalErr S then 1 else 0
  let L : Fin n → ℕ := fun j =>
    (if j ∈ roundSupp S 0 ∪ roundSupp S (Fin.last K) then 1 else 0) +
    ∑ t ∈ interiorRounds K, if j ∈ roundSupp S t then 1 else 0
  have hTL : ∀ j : Fin n, T_j j ≤ L j := by
    intro j; dsimp only [T_j, L]
    by_cases hj : j ∈ terminalErr S
    · rw [if_pos hj]
      simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : (Finset.univ.filter fun t : Fin (K + 1) => j ∈ roundSupp S t).Nonempty := by
        by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hj
      rcases hne with ⟨t, ht⟩
      have hjt := (Finset.mem_filter.mp ht).2
      by_cases ht0 : t = 0
      · subst ht0; rw [if_pos (Finset.mem_union_left _ hjt)]; omega
      · by_cases htL : t = Fin.last K
        · subst htL; rw [if_pos (Finset.mem_union_right _ hjt)]; omega
        · have h1 : 1 ≤ ∑ τ ∈ interiorRounds K, if j ∈ roundSupp S τ then 1 else 0 := by
            have htmem : t ∈ interiorRounds K := by simp [interiorRounds, ht0, htL]
            have hle1 := Finset.single_le_sum (f := fun τ => if j ∈ roundSupp S τ then 1 else 0)
              (fun _ _ => Nat.zero_le _) htmem
            dsimp only at hle1; rw [if_pos hjt] at hle1; exact hle1
          omega
    · rw [if_neg hj]; omega
  have hsum_TL : ∑ j : Fin n, T_j j = ∑ j : Fin n, L j := by
    have h1 : (terminalErr S).card = ∑ j : Fin n, T_j j := hcard_as_sum _
    have h2 : trajWeight S = ∑ j : Fin n, L j := by
      unfold trajWeight; dsimp only [L]
      rw [Finset.sum_add_distrib, ← hcard_as_sum]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hcard_as_sum _
    rw [← h1, ← h2, hterm]
  have hTL_eq : ∀ j : Fin n, T_j j = L j := by
    intro j; by_contra hne
    have := Finset.sum_lt_sum (fun i _ => hTL i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hTL j) hne⟩
    omega
  have hS_adm : isCSSDeadTimeTraj S := by
    intro j
    have hL_eq := hTL_eq j
    dsimp only [T_j, L] at hL_eq
    have hws_eq : wordSupport (S j) = Finset.univ.filter fun t : Fin (K + 1) => j ∈ roundSupp S t := by
      ext t; simp [wordSupport, roundSupp]
    have huniv : (Finset.univ : Finset (Fin (K + 1))) =
        insert 0 (insert (Fin.last K) (interiorRounds K)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter,
        true_and, true_iff]; tauto
    have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by simp [interiorRounds, h0ne]
    have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
    have hws_card : (wordSupport (S j)).card =
        (if j ∈ roundSupp S 0 then 1 else 0) + (if j ∈ roundSupp S (Fin.last K) then 1 else 0) +
        ∑ t ∈ interiorRounds K, if j ∈ roundSupp S t then 1 else 0 := by
      rw [hws_eq, Finset.card_filter, huniv, Finset.sum_insert hnot0, Finset.sum_insert hnotL]; omega
    by_cases hj : j ∈ terminalErr S
    · rw [if_pos hj] at hL_eq
      simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [← hws_eq] at hj
      -- `L j = 1` and `(wordSupport (S j)).card % 2 = 1` forces `(wordSupport (S j)).card = 1`!
      refine Or.inr (Or.inl ?_)
      by_cases h0 : j ∈ roundSupp S 0 <;> by_cases hL' : j ∈ roundSupp S (Fin.last K) <;>
        simp only [Finset.mem_union, h0, hL', ↓reduceIte, or_true, or_false,
          zero_add] at hL_eq hws_card <;> omega
    · rw [if_neg hj] at hL_eq
      refine Or.inl (Finset.card_eq_zero.mp ?_)
      by_cases h0 : j ∈ roundSupp S 0 <;> by_cases hL' : j ∈ roundSupp S (Fin.last K) <;>
        simp only [Finset.mem_union, h0, hL', ↓reduceIte, or_true, or_false,
          zero_add] at hL_eq hws_card <;> omega
  -- Step 2: qubit-by-qubit equality `L j = R j` gives `ζ t ⊆ roundSupp S t` and `roundSupp Z t = roundSupp S t \ ζ t`!
  let R : Fin n → ℕ := fun j =>
    (if j ∈ roundSupp Z 0 ∪ roundSupp Z (Fin.last K) then 1 else 0) +
    (∑ t ∈ interiorRounds K, if j ∈ roundSupp Z t then 1 else 0) +
    ∑ t : Fin (K + 1), if j ∈ ζ t then 1 else 0
  have hbg_split : ∀ j : Fin n, (∑ t : Fin (K + 1), if j ∈ ζ t then 1 else 0) =
      (if j ∈ ζ 0 then 1 else 0) + (if j ∈ ζ (Fin.last K) then 1 else 0) +
      ∑ t ∈ interiorRounds K, if j ∈ ζ t then 1 else 0 := by
    intro j
    have huniv : (Finset.univ : Finset (Fin (K + 1))) =
        insert 0 (insert (Fin.last K) (interiorRounds K)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter,
        true_and, true_iff]; tauto
    have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by simp [interiorRounds, h0ne]
    have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
    rw [huniv, Finset.sum_insert hnot0, Finset.sum_insert hnotL]; omega
  have hle : ∀ j : Fin n, L j ≤ R j := by
    intro j; dsimp only [L, R]; rw [hbg_split j]
    have hint_le : (∑ t ∈ interiorRounds K, if j ∈ roundSupp S t then 1 else 0) ≤
        (∑ t ∈ interiorRounds K, if j ∈ roundSupp Z t then 1 else 0) +
        ∑ t ∈ interiorRounds K, if j ∈ ζ t then 1 else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t _ => ?_
      dsimp only [S]; rw [roundSupp_totalTraj]
      by_cases h1 : j ∈ roundSupp Z t <;> by_cases h2 : j ∈ ζ t <;> simp [Finset.mem_symmDiff, h1, h2]
    have hbd_le : (if j ∈ roundSupp S 0 ∪ roundSupp S (Fin.last K) then 1 else 0) ≤
        (if j ∈ roundSupp Z 0 ∪ roundSupp Z (Fin.last K) then 1 else 0) +
        (if j ∈ ζ 0 then 1 else 0) + (if j ∈ ζ (Fin.last K) then 1 else 0) := by
      dsimp only [S]; rw [roundSupp_totalTraj, roundSupp_totalTraj]
      by_cases hA : j ∈ roundSupp Z 0 <;> by_cases hB : j ∈ roundSupp Z (Fin.last K) <;>
        by_cases hζ0 : j ∈ ζ 0 <;> by_cases hζL : j ∈ ζ (Fin.last K) <;>
        simp [Finset.mem_union, Finset.mem_symmDiff, hA, hB, hζ0, hζL]
    omega
  have hsum_LR : ∑ j : Fin n, L j = ∑ j : Fin n, R j := by
    have h1 : trajWeight S = ∑ j : Fin n, L j := by
      unfold trajWeight; dsimp only [L]
      rw [Finset.sum_add_distrib, ← hcard_as_sum]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hcard_as_sum _
    have h2 : trajWeight Z + bgWeight ζ = ∑ j : Fin n, R j := by
      unfold trajWeight bgWeight; dsimp only [R]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hcard_as_sum]
      congr 1; congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hcard_as_sum _
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hcard_as_sum _
    rw [← h1, ← h2, heq]
  have hLR_eq : ∀ j : Fin n, L j = R j := by
    intro j; by_contra hne
    have := Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hne⟩
    omega
  have hsub : ∀ t : Fin (K + 1), ζ t ⊆ roundSupp S t := by
    intro t j hj
    have hL_le1 : L j ≤ 1 := by rw [← hTL_eq j]; dsimp only [T_j]; split_ifs <;> omega
    have hR_eq : R j = L j := (hLR_eq j).symm
    by_contra hnotS
    -- Since `j ∈ ζ t` and `j ∉ roundSupp S t = roundSupp Z t ∆ ζ t`, we MUST have `j ∈ roundSupp Z t`!
    have hjZ : j ∈ roundSupp Z t := by
      dsimp only [S] at hnotS; rw [roundSupp_totalTraj, Finset.mem_symmDiff] at hnotS
      by_contra hnotZ; exact hnotS (Or.inr ⟨hj, hnotZ⟩)
    -- Then `R j ≥ 2`, contradicting `R j = L j ≤ 1`!
    have hR_ge2 : 2 ≤ R j := by
      dsimp only [R]
      have h1 : 1 ≤ ∑ τ : Fin (K + 1), if j ∈ ζ τ then 1 else 0 := by
        have := Finset.single_le_sum (f := fun τ => if j ∈ ζ τ then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        simpa [hj] using this
      have h2 : 1 ≤ (if j ∈ roundSupp Z 0 ∪ roundSupp Z (Fin.last K) then 1 else 0) +
          ∑ τ ∈ interiorRounds K, if j ∈ roundSupp Z τ then 1 else 0 := by
        by_cases ht0 : t = 0
        · subst ht0; rw [if_pos (Finset.mem_union_left _ hjZ)]; omega
        · by_cases htL : t = Fin.last K
          · subst htL; rw [if_pos (Finset.mem_union_right _ hjZ)]; omega
          · have htmem : t ∈ interiorRounds K := by simp [interiorRounds, ht0, htL]
            have hle1 := Finset.single_le_sum (f := fun τ => if j ∈ roundSupp Z τ then 1 else 0)
              (fun _ _ => Nat.zero_le _) htmem
            dsimp only at hle1; rw [if_pos hjZ] at hle1; omega
      omega
    omega
  refine ⟨hS_adm, hsub, fun t => ?_⟩
  ext j; rw [Finset.mem_sdiff]
  have hSt : roundSupp S t = symmDiff (roundSupp Z t) (ζ t) := roundSupp_totalTraj Z ζ t
  by_cases hj : j ∈ ζ t
  · have hjS : j ∈ roundSupp S t := hsub t hj
    rw [hSt, Finset.mem_symmDiff] at hjS
    have : j ∉ roundSupp Z t := by rcases hjS with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact absurd hj h; exact h]
    simp [hj, this]
  · rw [hSt, Finset.mem_symmDiff]; simp [hj]

set_option maxHeartbeats 1200000 in
/-- **Theorem S8 (Eq. (S54)) — Uniform leading-order convergence under simultaneous spatially
correlated background faults `p_s = λ_s p^{|s|}` and noisy intermediate readout `q^{K μ_min}/p → κ`**:
`p_j^{-(m+1)} W_{q_j, λ}(σ̃*, ℓ)` converges uniformly over `v ∈ [0, 1]` to:
- `P_0(v; λ)` (`ℓ = 0`),
- `P_{ℓ(Lbar)}(v; λ) + κ Q_ro(v; λ)` (`ℓ = ℓ(Lbar)`),
- `0` (`ℓ ∉ {0, ℓ(Lbar)}`). -/
theorem combined_witness_leading_limit {K : ℕ} (hK : 2 ≤ K)
    {lam : Finset (Fin n) → ℝ} (hlam0 : lam ∅ = 1) (hlam_nn : ∀ s, 0 ≤ lam s)
    {p q : ℕ → ℝ} {κ : ℝ} (_hκ0 : 0 ≤ κ)
    (hp_pos : ∀ᶠ j in atTop, 0 < p j) (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j) (hq_zero : Tendsto q atTop (𝓝 0))
    (hkap : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (ℓ : C.LogicalClass) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |combinedJointMass C P K (p j) v (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) ℓ /
          p j ^ (C.halfDist + 1) -
        (if ℓ = C.zeroClass then P0_corr C P lam v
         else if ℓ = C.barLClass then PL_corr C P lam v + κ * Q_ro_corr C P K lam v else 0)| < ε := by
  classical
  intro ε hε
  let yStar := noisyWitnessRecord C P K
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  let T_all : Finset ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) :=
    Finset.univ.filter fun Zζ =>
      C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = C.syndrome P.R ∧
      cssTrajClass C (P.S₁ ∪ P.S₂) (totalTraj Zζ.1 Zζ.2) = some ℓ
  have hT_eq : (Finset.univ.filter fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
      C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = yStar (Fin.last K) ∧
      cssTrajClass C (noisyRefCorr C P K yStar) (totalTraj Zζ.1 Zζ.2) = some ℓ) = T_all := by
    ext Zζ; simp [T_all, yStar, noisyWitnessRecord_last, noisyRefCorr_witness]
  let S_id := T_all.filter fun Zζ =>
    isCSSDeadTimeTraj Zζ.1 ∧ trajWeight Zζ.1 + bgWeight Zζ.2 = C.halfDist + 1 ∧
    interFlipCount (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar = 0
  let S_ro := T_all.filter fun Zζ =>
    isCSSDeadTimeTraj Zζ.1 ∧ trajWeight Zζ.1 + bgWeight Zζ.2 = C.halfDist ∧
    interFlipCount (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar = K * muMin C P
  let S_rem := T_all \ (S_id ∪ S_ro)
  have hdisj_id_ro : Disjoint S_id S_ro := by
    rw [Finset.disjoint_left]; intro Zζ h1 h2
    have w1 := (Finset.mem_filter.mp h1).2.2.1
    have w2 := (Finset.mem_filter.mp h2).2.2.1
    omega
  have hsub_T : S_id ∪ S_ro ⊆ T_all :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set M_lam : ℝ := max 1 (∑ s : Finset (Fin n), lam s)
  have hM_ge1 : 1 ≤ M_lam := le_max_left _ _
  have hM_pos : 0 < M_lam := lt_of_lt_of_le zero_lt_one hM_ge1
  -- Exact sum over `S_id` equals `P0_corr` (if `ℓ = 0`), `PL_corr` (if `ℓ = barLClass`), or `0`!
  have hS_id_sum : ∀ {p' v' q' : ℝ}, 0 < p' →
      ∀ Zζ ∈ S_id,
      (multiWordProb p' (cssDeadTimeRet K v') Zζ.1 * bgSeqProb (bgStepProb lam p') Zζ.2 *
        noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p' ^ (C.halfDist + 1) =
      (1 - ((K : ℝ) + 1) * p' + p' * v') ^ (n - trajWeight Zζ.1) *
        (bgStepProb lam p' ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card *
        (1 - q') ^ (K * r) *
        ((∏ t : Fin (K + 1), lam (Zζ.2 t)) *
          (1 - v') ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
          v' ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card) := by
    intro p' v' q' hp'0 Zζ hZζ
    simp only [S_id, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZζ
    rcases hZζ with ⟨⟨hsyn, _⟩, hadm, hw, hfl⟩
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p' v' hadm
    have hbg := bgSeqProb_exact hlam0 p' Zζ.2
    unfold noisyReadoutProb
    rw [hex, hbg, if_pos (by dsimp only [yStar]; rw [cumSyndromeRecord_last, noisyWitnessRecord_last, hsyn]),
      hfl, pow_zero, one_mul, Nat.sub_zero]
    have htr : (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card +
        ∑ t ∈ interiorRounds K, (roundSupp Zζ.1 t).card = trajWeight Zζ.1 := rfl
    rw [htr]
    have hpow : p' ^ trajWeight Zζ.1 * p' ^ bgWeight Zζ.2 = p' ^ (C.halfDist + 1) := by
      rw [← pow_add, hw]
    have hne : p' ^ (C.halfDist + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hp'0)
    rw [div_eq_iff hne, ← hpow]
    ring
  -- Exact sum over `S_ro`
  have hS_ro_sum : ∀ {p' v' q' : ℝ}, 0 < p' →
      ∀ Zζ ∈ S_ro,
      (multiWordProb p' (cssDeadTimeRet K v') Zζ.1 * bgSeqProb (bgStepProb lam p') Zζ.2 *
        noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p' ^ (C.halfDist + 1) =
      (q' ^ (K * muMin C P) / p') * (1 - q') ^ (K * r - K * muMin C P) *
        (1 - ((K : ℝ) + 1) * p' + p' * v') ^ (n - trajWeight Zζ.1) *
        (bgStepProb lam p' ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card *
        ((∏ t : Fin (K + 1), lam (Zζ.2 t)) *
          (1 - v') ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
          v' ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card) := by
    intro p' v' q' hp'0 Zζ hZζ
    simp only [S_ro, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZζ
    rcases hZζ with ⟨⟨hsyn, _⟩, hadm, hw, hfl⟩
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p' v' hadm
    have hbg := bgSeqProb_exact hlam0 p' Zζ.2
    unfold noisyReadoutProb
    rw [hex, hbg, if_pos (by dsimp only [yStar]; rw [cumSyndromeRecord_last, noisyWitnessRecord_last, hsyn]), hfl]
    have htr : (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card +
        ∑ t ∈ interiorRounds K, (roundSupp Zζ.1 t).card = trajWeight Zζ.1 := rfl
    rw [htr]
    have hpow : p' ^ trajWeight Zζ.1 * p' ^ bgWeight Zζ.2 = p' ^ C.halfDist := by
      rw [← pow_add, hw]
    have hne1 : p' ≠ 0 := ne_of_gt hp'0
    have hne : p' ^ (C.halfDist + 1) ≠ 0 := pow_ne_zero _ hne1
    rw [div_eq_iff hne, pow_succ, ← hpow]
    have hcancel : (q' ^ (K * muMin C P) / p') * p' = q' ^ (K * muMin C P) := div_mul_cancel₀ _ hne1
    linear_combination
      -(1 - q') ^ (K * r - K * muMin C P) * (1 - ((K : ℝ) + 1) * p' + p' * v') ^ (n - trajWeight Zζ.1) *
        (bgStepProb lam p' ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card *
        ((∏ t : Fin (K + 1), lam (Zζ.2 t)) *
          (1 - v') ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
          v' ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card) *
        (p' ^ trajWeight Zζ.1 * p' ^ bgWeight Zζ.2) * hcancel
  -- Exact polynomial identifications of the unweighted sums over `S_id` and `S_ro`!
  have hId_poly : ∀ v : ℝ,
      (∑ Zζ ∈ S_id, (∏ t : Fin (K + 1), lam (Zζ.2 t)) *
        (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
        v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card) =
      (if ℓ = C.zeroClass then P0_corr C P lam v
       else if ℓ = C.barLClass then PL_corr C P lam v else 0) := by
    intro v
    -- Every `Zζ ∈ S_id` maps bijectively via `(Z, ζ) ↦ ((A_S, B_S), ζ 0, ζ (last K))` onto
    -- `leadBoundaryPairs C P ℓ × (A_S \ B_S).powerset × (B_S \ A_S).powerset`!
    let mkPair : (Finset (Fin n) × Finset (Fin n)) × Finset (Fin n) × Finset (Fin n) →
        (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) := fun ⟨AB, s₁, s₂⟩ =>
      let ζ : Fin (K + 1) → Finset (Fin n) := fun t => if t = 0 then s₁ else if t = Fin.last K then s₂ else ∅
      (totalTraj (boundaryTraj K AB) ζ, ζ)
    have hmk_props : ∀ (AB : Finset (Fin n) × Finset (Fin n)) (s₁ s₂ : Finset (Fin n)),
        AB ∈ leadBoundaryPairs C P ℓ → s₁ ⊆ AB.1 \ AB.2 → s₂ ⊆ AB.2 \ AB.1 →
        mkPair (AB, s₁, s₂) ∈ S_id ∧
        (∏ t : Fin (K + 1), lam ((mkPair (AB, s₁, s₂)).2 t)) = lam s₁ * lam s₂ ∧
        roundSupp (mkPair (AB, s₁, s₂)).1 0 = AB.1 \ s₁ ∧
        roundSupp (mkPair (AB, s₁, s₂)).1 (Fin.last K) = AB.2 \ s₂ ∧
        roundSupp (mkPair (AB, s₁, s₂)).1 0 ∩ roundSupp (mkPair (AB, s₁, s₂)).1 (Fin.last K) = AB.1 ∩ AB.2 ∧
        (symmDiff (roundSupp (mkPair (AB, s₁, s₂)).1 0) (roundSupp (mkPair (AB, s₁, s₂)).1 (Fin.last K))).card =
          (symmDiff AB.1 AB.2).card - s₁.card - s₂.card := by
      intro AB s₁ s₂ hAB hs₁ hs₂
      let ζ : Fin (K + 1) → Finset (Fin n) := fun t => if t = 0 then s₁ else if t = Fin.last K then s₂ else ∅
      let S := boundaryTraj K AB
      let Z := totalTraj S ζ
      have htot : totalTraj Z ζ = S := totalTraj_involutive S ζ
      have hS0 : roundSupp S 0 = AB.1 := by ext q; simp [roundSupp, S, boundaryTraj]
      have hSL : roundSupp S (Fin.last K) = AB.2 := by ext q; simp [roundSupp, S, boundaryTraj, h0ne.symm]
      have hSInt : ∀ t ∈ interiorRounds K, roundSupp S t = ∅ := by
        intro t ht; ext q; simp [roundSupp, S, boundaryTraj, (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2]
      have hs₁_subA : s₁ ⊆ AB.1 := fun x hx => (Finset.mem_sdiff.mp (hs₁ hx)).1
      have hs₂_subB : s₂ ⊆ AB.2 := fun x hx => (Finset.mem_sdiff.mp (hs₂ hx)).1
      have hs₁_disjB : Disjoint s₁ AB.2 := Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hs₁ hx)).2
      have hs₂_disjA : Disjoint s₂ AB.1 := Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hs₂ hx)).2
      have hZ0 : roundSupp Z 0 = AB.1 \ s₁ := by
        rw [roundSupp_totalTraj, hS0]; simp only [ζ, ↓reduceIte]
        ext q; rw [Finset.mem_symmDiff, Finset.mem_sdiff]
        by_cases h1 : q ∈ s₁
        · simp [h1, hs₁_subA h1]
        · simp [h1]
      have hZL : roundSupp Z (Fin.last K) = AB.2 \ s₂ := by
        rw [roundSupp_totalTraj, hSL]; simp only [ζ, if_neg h0ne.symm, ↓reduceIte]
        ext q; rw [Finset.mem_symmDiff, Finset.mem_sdiff]
        by_cases h2 : q ∈ s₂
        · simp [h2, hs₂_subB h2]
        · simp [h2]
      have hZInt : ∀ t ∈ interiorRounds K, roundSupp Z t = ∅ := by
        intro t ht; rw [roundSupp_totalTraj, hSInt t ht]
        have ht0 := (Finset.mem_filter.mp ht).2.1; have htL := (Finset.mem_filter.mp ht).2.2
        simp [ζ, ht0, htL]
      have hadm : isCSSDeadTimeTraj Z := by
        intro q
        have hws_sub : wordSupport (Z q) ⊆ {0, Fin.last K} := by
          intro t ht
          by_contra hnot
          have ht0 : t ≠ 0 := fun h => hnot (by simp [h])
          have htL : t ≠ Fin.last K := fun h => hnot (by simp [h])
          have hq : q ∈ roundSupp Z t := by simpa [wordSupport, roundSupp] using ht
          rw [hZInt t (by simp [interiorRounds, ht0, htL])] at hq; exact Finset.notMem_empty q hq
        have hle2 : (wordSupport (Z q)).card ≤ 2 :=
          le_trans (Finset.card_le_card hws_sub) (le_of_eq (Finset.card_pair h0ne))
        by_cases h0 : wordSupport (Z q) = ∅
        · exact Or.inl h0
        · by_cases h1 : (wordSupport (Z q)).card = 1
          · exact Or.inr (Or.inl h1)
          · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
            have h2 : (wordSupport (Z q)).card = 2 := by omega
            have hcard_pair : ({0, Fin.last K} : Finset (Fin (K + 1))).card = 2 :=
              Finset.card_pair h0ne
            exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hws_sub (by omega)))
      have hprod_lam : (∏ t : Fin (K + 1), lam (ζ t)) = lam s₁ * lam s₂ := by
        have huniv : (Finset.univ : Finset (Fin (K + 1))) =
            insert 0 (insert (Fin.last K) (interiorRounds K)) := by
          ext t; simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter,
            true_and, true_iff]; tauto
        have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by simp [interiorRounds, h0ne]
        have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
        rw [huniv, Finset.prod_insert hnot0, Finset.prod_insert hnotL]
        have hint1 : ∏ t ∈ interiorRounds K, lam (ζ t) = 1 :=
          Finset.prod_eq_one fun t ht => by
            simp [ζ, (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2, hlam0]
        rw [hint1, mul_one]; simp [ζ, h0ne.symm]
      have hbg_w : bgWeight ζ = s₁.card + s₂.card := by
        unfold bgWeight
        have huniv : (Finset.univ : Finset (Fin (K + 1))) =
            insert 0 (insert (Fin.last K) (interiorRounds K)) := by
          ext t; simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter,
            true_and, true_iff]; tauto
        have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by simp [interiorRounds, h0ne]
        have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
        rw [huniv, Finset.sum_insert hnot0, Finset.sum_insert hnotL]
        have hint0 : ∑ t ∈ interiorRounds K, (ζ t).card = 0 :=
          Finset.sum_eq_zero fun t ht => by
            simp [ζ, (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2]
        rw [hint0, add_zero]; simp [ζ, h0ne.symm]
      have hU_eq : (AB.1 \ s₁) ∪ (AB.2 \ s₂) = (AB.1 ∪ AB.2) \ (s₁ ∪ s₂) := by
        ext q; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hA, hns1⟩ | ⟨hB, hns2⟩)
          · exact ⟨Or.inl hA, by rintro (h | h); exact hns1 h; exact Finset.disjoint_left.mp hs₂_disjA h hA⟩
          · exact ⟨Or.inr hB, by rintro (h | h); exact Finset.disjoint_left.mp hs₁_disjB h hB; exact hns2 h⟩
        · rintro ⟨hA | hB, hns⟩
          · exact Or.inl ⟨hA, fun h => hns (Or.inl h)⟩
          · exact Or.inr ⟨hB, fun h => hns (Or.inr h)⟩
      have hdisj_s12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        Finset.disjoint_left.mp hs₂_disjA hx2 (hs₁_subA hx1)
      have hs12_subU : s₁ ∪ s₂ ⊆ AB.1 ∪ AB.2 := Finset.union_subset_union hs₁_subA hs₂_subB
      have hw_sum : trajWeight Z + bgWeight ζ = C.halfDist + 1 := by
        unfold trajWeight
        have hint0 : ∑ t ∈ interiorRounds K, (roundSupp Z t).card = 0 :=
          Finset.sum_eq_zero fun t ht => by simp [hZInt t ht]
        rw [hZ0, hZL, hint0, add_zero, hU_eq, Finset.card_sdiff_of_subset hs12_subU, hbg_w,
          Finset.card_union_of_disjoint hdisj_s12]
        have hABu := (Finset.mem_filter.mp hAB).2.2.2.1
        have hle := Finset.card_le_card hs12_subU
        rw [Finset.card_union_of_disjoint hdisj_s12] at hle
        omega
      have hinter_eq : (AB.1 \ s₁) ∩ (AB.2 \ s₂) = AB.1 ∩ AB.2 := by
        ext q; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hA, _⟩, ⟨hB, _⟩⟩; exact ⟨hA, hB⟩
        · rintro ⟨hA, hB⟩
          exact ⟨⟨hA, fun h => Finset.disjoint_left.mp hs₁_disjB h hB⟩,
                 ⟨hB, fun h => Finset.disjoint_left.mp hs₂_disjA h hA⟩⟩
      have hsd_eq : symmDiff (AB.1 \ s₁) (AB.2 \ s₂) = symmDiff AB.1 AB.2 \ (s₁ ∪ s₂) := by
        ext q; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro (⟨⟨hA, hns1⟩, hnB⟩ | ⟨⟨hB, hns2⟩, hnA⟩)
          · have hnotB : q ∉ AB.2 := fun hB => hnB ⟨hB, fun h => Finset.disjoint_left.mp hs₂_disjA h hA⟩
            exact ⟨Or.inl ⟨hA, hnotB⟩, by rintro (h | h); exact hns1 h; exact Finset.disjoint_left.mp hs₂_disjA h hA⟩
          · have hnotA : q ∉ AB.1 := fun hA => hnA ⟨hA, fun h => Finset.disjoint_left.mp hs₁_disjB h hB⟩
            exact ⟨Or.inr ⟨hB, hnotA⟩, by rintro (h | h); exact Finset.disjoint_left.mp hs₁_disjB h hB; exact hns2 h⟩
        · rintro ⟨⟨hA, hnB⟩ | ⟨hB, hnA⟩, hns⟩
          · exact Or.inl ⟨⟨hA, fun h => hns (Or.inl h)⟩, fun h => hnB h.1⟩
          · exact Or.inr ⟨⟨hB, fun h => hns (Or.inr h)⟩, fun h => hnA h.1⟩
      have hs12_subSD : s₁ ∪ s₂ ⊆ symmDiff AB.1 AB.2 := by
        intro q hq; rw [Finset.mem_symmDiff]
        rcases Finset.mem_union.mp hq with h1 | h2
        · exact Or.inl (Finset.mem_sdiff.mp (hs₁ h1))
        · exact Or.inr (Finset.mem_sdiff.mp (hs₂ h2))
      have hsd_card : (symmDiff (AB.1 \ s₁) (AB.2 \ s₂)).card =
          (symmDiff AB.1 AB.2).card - s₁.card - s₂.card := by
        rw [hsd_eq, Finset.card_sdiff_of_subset hs12_subSD, Finset.card_union_of_disjoint hdisj_s12]; omega
      -- Verify `S` matches `witnessRecord P K` and `cssTrajClass = some ℓ`
      have hABf := (Finset.mem_filter.mp hAB).2
      have hS_term : terminalErr S = symmDiff AB.1 AB.2 := by
        ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_symmDiff]
        have hf : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp S t) =
            (if q ∈ AB.1 then {0} else ∅) ∪ (if q ∈ AB.2 then {Fin.last K} else ∅) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, S, boundaryTraj]
          by_cases ht0 : t = 0
          · subst ht0; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne]
          · by_cases htL : t = Fin.last K
            · subst htL; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne.symm]
            · by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, ht0, htL]
        rw [hf]
        by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, Finset.card_pair h0ne]
      have hS_syn : C.syndrome (terminalErr S) = C.syndrome P.R := by
        rw [hS_term, C.syndrome_symmDiff, hABf.1, hABf.2.1, ← C.syndrome_symmDiff,
          symmDiff_eq_union_of_disjoint P.disj_12, C.syndrome_eq_iff_symmDiff_inKer,
          WitnessPartition_symmDiff_12_R]
        exact C.minLogical_inKer
      have hS_cls : cssTrajClass C (P.S₁ ∪ P.S₂) S = some ℓ := by
        obtain ⟨hker, hcls⟩ := hABf.2.2.2
        unfold cssTrajClass; rw [hS_term, dif_pos hker, hcls]
      have hS_fl : interFlipCount (cumSyndromeRecord C S) yStar = 0 := by
        rw [interFlipCount_eq_zero_iff]; intro t
        have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
        have hcum : cumErr S t.castSucc = AB.1 := by
          ext q; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
          have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
              fun τ => q ∈ roundSupp S τ) = if q ∈ AB.1 then {0} else ∅ := by
            ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, roundSupp, S, boundaryTraj]
            by_cases hτ0 : τ = 0
            · subst hτ0; by_cases h1 : q ∈ AB.1 <;> simp [h1]
            · have hneL : τ ≤ t.castSucc → τ ≠ Fin.last K := by
                intro hle hL; rw [hL] at hle
                have := Fin.le_iff_val_le_val.mp hle
                simp only [Fin.val_last, Fin.val_castSucc] at this; omega
              by_cases hle : τ ≤ t.castSucc
              · by_cases h1 : q ∈ AB.1 <;> simp [hτ0, hle, hneL hle, h1]
              · by_cases h1 : q ∈ AB.1 <;> simp [hτ0, hle, h1]
          rw [hf]; by_cases h1 : q ∈ AB.1 <;> simp [h1]
        simp only [cumSyndromeRecord, hcum, yStar, noisyWitnessRecord, if_neg hne, hABf.1]
      refine ⟨?_, hprod_lam, hZ0, hZL, by rw [hZ0, hZL, hinter_eq], by rw [hZ0, hZL, hsd_card]⟩
      change (Z, ζ) ∈ S_id
      simp only [S_id, T_all, Finset.mem_filter, Finset.mem_univ, true_and, htot]
      exact ⟨⟨hS_syn, hS_cls⟩, hadm, hw_sum, hS_fl⟩
    -- Build the finite index set `Idx = ∑_{AB ∈ leadBoundaryPairs ℓ} (AB.1 \ AB.2).powerset × (AB.2 \ AB.1).powerset`
    let Idx : Finset ((Finset (Fin n) × Finset (Fin n)) × Finset (Fin n) × Finset (Fin n)) :=
      (leadBoundaryPairs C P ℓ).biUnion fun AB =>
        (AB.1 \ AB.2).powerset.biUnion fun s₁ =>
          (AB.2 \ AB.1).powerset.image fun s₂ => (AB, s₁, s₂)
    have hS_id_eq_image : S_id = Idx.image mkPair := by
      ext Zζ
      constructor
      · intro hZζ
        have hZζ' := Finset.mem_filter.mp hZζ
        rcases hZζ' with ⟨hT, hadm, hw, hfl⟩
        rcases (Finset.mem_filter.mp hT).2 with ⟨hsyn, hcls⟩
        set S := totalTraj Zζ.1 Zζ.2
        have hrec : cssSyndromeRecord C S = witnessRecord P K := by
          rw [← cumSyndromeRecord_eq_noisyWitness_iff C P hK]
          funext t
          by_cases ht : t = Fin.last K
          · subst ht; rw [cumSyndromeRecord_last, noisyWitnessRecord_last, hsyn]
          · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
            exact (interFlipCount_eq_zero_iff _ _).mp hfl t'
        have hst1 := css_stage1_interior_subleading C P hK hrec
        have hexcl : trajWeight S ≤ trajWeight Zζ.1 + bgWeight Zζ.2 := deadtime_exclusivity_ineq hK hadm Zζ.2
        have hminS : trajWeight S = C.halfDist + 1 := by omega
        have hst23 := css_stage2_stage3_classification C P hK hrec hminS
        have hbd := deadtime_exclusivity_eq_boundary hK (show trajWeight (totalTraj Zζ.1 Zζ.2) = trajWeight Zζ.1 + bgWeight Zζ.2 by dsimp only [S] at hminS; omega) hst23.1
        set AB := (roundSupp S 0, roundSupp S (Fin.last K))
        have hS_eq : S = boundaryTraj K AB := by
          funext q t
          by_cases ht0 : t = 0
          · subst ht0; simp only [boundaryTraj, ↓reduceIte, AB, roundSupp, Finset.mem_filter,
              Finset.mem_univ, true_and]; cases S q 0 <;> simp
          · by_cases htL : t = Fin.last K
            · subst htL; simp only [boundaryTraj, if_neg ht0, ↓reduceIte, AB, roundSupp, Finset.mem_filter,
                Finset.mem_univ, true_and]; cases S q (Fin.last K) <;> simp
            · have hm := hst23.1 t (by simp [interiorRounds, ht0, htL])
              have hnf : q ∉ roundSupp S t := by rw [hm]; exact Finset.notMem_empty q
              simp only [roundSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hnf
              cases h : S q t <;> simp_all [boundaryTraj]
        have hζ_eq : Zζ.2 = fun t => if t = 0 then Zζ.2 0 else if t = Fin.last K then Zζ.2 (Fin.last K) else ∅ := by
          funext t
          by_cases ht0 : t = 0
          · subst ht0; simp
          · by_cases htL : t = Fin.last K
            · subst htL; simp [ht0]
            · simp [ht0, htL, (hbd.1 t (by simp [interiorRounds, ht0, htL])).2]
        have hAB_mem : AB ∈ leadBoundaryPairs C P ℓ := by
          have hdec := witness_compatible_decomp C P hK hrec
          have hA_syn : C.syndrome AB.1 = C.syndrome P.S₁ := (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hdec.1
          have hB_syn : C.syndrome AB.2 = C.syndrome P.S₂ := (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hdec.2.1
          have hU : (AB.1 ∪ AB.2).card = C.halfDist + 1 := by
            unfold trajWeight at hminS
            have hint0 : ∑ t ∈ interiorRounds K, (roundSupp S t).card = 0 :=
              Finset.sum_eq_zero fun t ht => by simp [hst23.1 t ht]
            rw [hint0, add_zero] at hminS; exact hminS
          have hterm_eq : terminalErr S = symmDiff AB.1 AB.2 := by
            rw [hS_eq]; ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_symmDiff]
            have hf : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp (boundaryTraj K AB) t) =
                (if q ∈ AB.1 then {0} else ∅) ∪ (if q ∈ AB.2 then {Fin.last K} else ∅) := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, boundaryTraj]
              by_cases ht0 : t = 0
              · subst ht0; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne]
              · by_cases htL : t = Fin.last K
                · subst htL; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne.symm]
                · by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, ht0, htL]
            rw [hf]; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, Finset.card_pair h0ne]
          simp only [leadBoundaryPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hA_syn, hB_syn, hU, ?_⟩
          unfold cssTrajClass at hcls
          rw [hterm_eq] at hcls
          split_ifs at hcls with hker
          exact ⟨hker, Option.some.inj hcls⟩
        refine Finset.mem_image.mpr ⟨(AB, Zζ.2 0, Zζ.2 (Fin.last K)), ?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨AB, hAB_mem,
            Finset.mem_biUnion.mpr ⟨Zζ.2 0, Finset.mem_powerset.mpr hbd.2.1,
              Finset.mem_image.mpr ⟨Zζ.2 (Fin.last K), Finset.mem_powerset.mpr hbd.2.2.1, rfl⟩⟩⟩
        · dsimp only [mkPair]
          apply Prod.ext
          · rw [← hζ_eq, ← hS_eq, totalTraj_involutive]
          · exact hζ_eq.symm
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨AB, s₁, s₂⟩, hIdx, rfl⟩
        rcases Finset.mem_biUnion.mp hIdx with ⟨AB', hAB', h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨s₁', hs₁', h2⟩
        rcases Finset.mem_image.mp h2 with ⟨s₂', hs₂', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, h23⟩
        rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        exact (hmk_props AB' s₁' s₂' hAB' (Finset.mem_powerset.mp hs₁') (Finset.mem_powerset.mp hs₂')).1
    have hinj_mk : Set.InjOn mkPair Idx := by
      intro ⟨AB₁, s₁, s₂⟩ _ ⟨AB₂, t₁, t₂⟩ _ heq
      have hζ := congrArg Prod.snd heq
      have hs₁ : s₁ = t₁ := by simpa [mkPair] using congrFun hζ 0
      have hs₂ : s₂ = t₂ := by simpa [mkPair, h0ne.symm] using congrFun hζ (Fin.last K)
      subst hs₁; subst hs₂
      have hZ := congrArg Prod.fst heq
      have hS : boundaryTraj K AB₁ = boundaryTraj K AB₂ := by
        have h1 : totalTraj (mkPair (AB₁, s₁, s₂)).1 (mkPair (AB₁, s₁, s₂)).2 =
            totalTraj (mkPair (AB₂, s₁, s₂)).1 (mkPair (AB₂, s₁, s₂)).2 := by rw [heq]
        simpa [mkPair, totalTraj_involutive] using h1
      have hA : AB₁.1 = AB₂.1 := by
        ext q; have := congrFun (congrFun hS q) 0; simp [boundaryTraj] at this; exact this
      have hB : AB₁.2 = AB₂.2 := by
        ext q; have := congrFun (congrFun hS q) (Fin.last K); simp [boundaryTraj, h0ne.symm] at this; exact this
      exact Prod.ext (Prod.ext hA hB) rfl
    -- Rewrite the sum over `S_id` as nested sum over `AB ∈ leadBoundaryPairs ℓ`, `s₁`, `s₂`
    rw [hS_id_eq_image, Finset.sum_image hinj_mk]
    have hsum_idx : ∀ f : ((Finset (Fin n) × Finset (Fin n)) × Finset (Fin n) × Finset (Fin n)) → ℝ,
        ∑ x ∈ Idx, f x =
        ∑ AB ∈ leadBoundaryPairs C P ℓ, ∑ s₁ ∈ (AB.1 \ AB.2).powerset,
          ∑ s₂ ∈ (AB.2 \ AB.1).powerset, f (AB, s₁, s₂) := by
      intro f
      dsimp only [Idx]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun AB _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_image]
          intro a _ b _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
        · intro a _ b _ hne; simp only [Function.onFun, Finset.disjoint_left]
          intro x h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      · intro a _ b _ hne; simp only [Function.onFun, Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
        rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
        rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hsum_idx]
    by_cases h0 : ℓ = C.zeroClass
    · subst h0; simp only [↓reduceIte]; unfold P0_corr
      refine Finset.sum_congr rfl fun AB hAB => ?_
      -- For `AB ∈ leadBoundaryPairs zeroClass`, `AB.1 ∩ AB.2 = ∅`, so `AB.1 \ AB.2 = AB.1`, `AB.2 \ AB.1 = AB.2`, `|AB.1 ∆ AB.2| = m + 1`!
      have hABf := (Finset.mem_filter.mp hAB).2
      have hst23 := css_stage2_stage3_classification C P hK (Z := boundaryTraj K AB) (by
        rw [← cumSyndromeRecord_eq_noisyWitness_iff C P hK]
        funext t
        by_cases ht : t = Fin.last K
        · subst ht; rw [cumSyndromeRecord_last, noisyWitnessRecord_last]
          have hte : terminalErr (boundaryTraj K AB) = symmDiff AB.1 AB.2 := by
            ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
            have hf : (Finset.univ.filter fun τ : Fin (K + 1) => q ∈ roundSupp (boundaryTraj K AB) τ) =
                (if q ∈ AB.1 then {0} else ∅) ∪ (if q ∈ AB.2 then {Fin.last K} else ∅) := by
              ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, boundaryTraj]
              by_cases hτ0 : τ = 0
              · subst hτ0; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne]
              · by_cases hτL : τ = Fin.last K
                · subst hτL; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne.symm]
                · by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, hτ0, hτL]
            rw [hf]; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, Finset.card_pair h0ne]
          rw [hte, C.syndrome_symmDiff, hABf.1, hABf.2.1, ← C.syndrome_symmDiff,
            symmDiff_eq_union_of_disjoint P.disj_12, C.syndrome_eq_iff_symmDiff_inKer,
            WitnessPartition_symmDiff_12_R]; exact C.minLogical_inKer
        · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
          have hcum : cumErr (boundaryTraj K AB) t'.castSucc = AB.1 := by
            ext q; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
            have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t'.castSucc).filter
                fun τ => q ∈ roundSupp (boundaryTraj K AB) τ) = if q ∈ AB.1 then {0} else ∅ := by
              ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, roundSupp, boundaryTraj]
              by_cases hτ0 : τ = 0
              · subst hτ0; by_cases h1 : q ∈ AB.1 <;> simp [h1]
              · have hneL : τ ≤ t'.castSucc → τ ≠ Fin.last K := by
                  intro hle hL; rw [hL] at hle
                  have := Fin.le_iff_val_le_val.mp hle
                  simp only [Fin.val_last, Fin.val_castSucc] at this; omega
                by_cases hle : τ ≤ t'.castSucc
                · by_cases h1 : q ∈ AB.1 <;> simp [hτ0, hle, hneL hle, h1]
                · by_cases h1 : q ∈ AB.1 <;> simp [hτ0, hle, h1]
            rw [hf]; by_cases h1 : q ∈ AB.1 <;> simp [h1]
          simp [cumSyndromeRecord, hcum, noisyWitnessRecord, Fin.castSucc_ne_last t', hABf.1]) (by
        unfold trajWeight
        have hr0 : roundSupp (boundaryTraj K AB) 0 = AB.1 := by ext q; simp [roundSupp, boundaryTraj]
        have hrL : roundSupp (boundaryTraj K AB) (Fin.last K) = AB.2 := by ext q; simp [roundSupp, boundaryTraj, h0ne.symm]
        have hint0 : ∑ t ∈ interiorRounds K, (roundSupp (boundaryTraj K AB) t).card = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have : roundSupp (boundaryTraj K AB) t = ∅ := by
              ext q; simp [roundSupp, boundaryTraj, (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2]
            simp [this]
        rw [hr0, hrL, hint0, add_zero]; exact hABf.2.2.1)
      have hbt_cls : cssTrajClass C (P.S₁ ∪ P.S₂) (boundaryTraj K AB) = some C.zeroClass := by
        obtain ⟨hker, hcls⟩ := hABf.2.2.2
        have hte : terminalErr (boundaryTraj K AB) = symmDiff AB.1 AB.2 := by
          ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
          have hf : (Finset.univ.filter fun τ : Fin (K + 1) => q ∈ roundSupp (boundaryTraj K AB) τ) =
              (if q ∈ AB.1 then {0} else ∅) ∪ (if q ∈ AB.2 then {Fin.last K} else ∅) := by
            ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, boundaryTraj]
            by_cases hτ0 : τ = 0
            · subst hτ0; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne]
            · by_cases hτL : τ = Fin.last K
              · subst hτL; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne.symm]
              · by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, hτ0, hτL]
          rw [hf]; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, Finset.card_pair h0ne]
        unfold cssTrajClass; rw [hte, dif_pos hker, hcls]
      have h0_info := hst23.2.1 hbt_cls
      have hr0 : roundSupp (boundaryTraj K AB) 0 = AB.1 := by ext q; simp [roundSupp, boundaryTraj]
      have hrL : roundSupp (boundaryTraj K AB) (Fin.last K) = AB.2 := by ext q; simp [roundSupp, boundaryTraj, h0ne.symm]
      rw [hr0, hrL] at h0_info
      have hdisj : Disjoint AB.1 AB.2 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0_info.2.2)
      have hs1_eq : AB.1 \ AB.2 = AB.1 := Finset.sdiff_eq_self_of_disjoint hdisj
      have hs2_eq : AB.2 \ AB.1 = AB.2 := Finset.sdiff_eq_self_of_disjoint hdisj.symm
      rw [hs1_eq, hs2_eq]
      refine Finset.sum_congr rfl fun s₁ hs₁ => Finset.sum_congr rfl fun s₂ hs₂ => ?_
      have hp := hmk_props AB s₁ s₂ hAB (hs1_eq.symm ▸ Finset.mem_powerset.mp hs₁)
        (hs2_eq.symm ▸ Finset.mem_powerset.mp hs₂)
      rw [hp.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, h0_info.2.1, h0_info.2.2, pow_zero, mul_one]
    · by_cases hb : ℓ = C.barLClass
      · subst hb; simp only [h0, ↓reduceIte]; unfold PL_corr; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun AB hAB => ?_
        rw [Finset.mul_sum]
        have hABf := (Finset.mem_filter.mp hAB).2
        have hst23 := css_stage2_stage3_classification C P hK (Z := boundaryTraj K AB) (by
          rw [← cumSyndromeRecord_eq_noisyWitness_iff C P hK]
          funext t
          by_cases ht : t = Fin.last K
          · subst ht; rw [cumSyndromeRecord_last, noisyWitnessRecord_last]
            have hte : terminalErr (boundaryTraj K AB) = symmDiff AB.1 AB.2 := by
              ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
              have hf : (Finset.univ.filter fun τ : Fin (K + 1) => q ∈ roundSupp (boundaryTraj K AB) τ) =
                  (if q ∈ AB.1 then {0} else ∅) ∪ (if q ∈ AB.2 then {Fin.last K} else ∅) := by
                ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, boundaryTraj]
                by_cases hτ0 : τ = 0
                · subst hτ0; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne]
                · by_cases hτL : τ = Fin.last K
                  · subst hτL; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne.symm]
                  · by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, hτ0, hτL]
              rw [hf]; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, Finset.card_pair h0ne]
            rw [hte, C.syndrome_symmDiff, hABf.1, hABf.2.1, ← C.syndrome_symmDiff,
              symmDiff_eq_union_of_disjoint P.disj_12, C.syndrome_eq_iff_symmDiff_inKer,
              WitnessPartition_symmDiff_12_R]; exact C.minLogical_inKer
          · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
            have hcum : cumErr (boundaryTraj K AB) t'.castSucc = AB.1 := by
              ext q; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
              have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t'.castSucc).filter
                  fun τ => q ∈ roundSupp (boundaryTraj K AB) τ) = if q ∈ AB.1 then {0} else ∅ := by
                ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, roundSupp, boundaryTraj]
                by_cases hτ0 : τ = 0
                · subst hτ0; by_cases h1 : q ∈ AB.1 <;> simp [h1]
                · have hneL : τ ≤ t'.castSucc → τ ≠ Fin.last K := by
                    intro hle hL; rw [hL] at hle
                    have := Fin.le_iff_val_le_val.mp hle
                    simp only [Fin.val_last, Fin.val_castSucc] at this; omega
                  by_cases hle : τ ≤ t'.castSucc
                  · by_cases h1 : q ∈ AB.1 <;> simp [hτ0, hle, hneL hle, h1]
                  · by_cases h1 : q ∈ AB.1 <;> simp [hτ0, hle, h1]
              rw [hf]; by_cases h1 : q ∈ AB.1 <;> simp [h1]
            simp [cumSyndromeRecord, hcum, noisyWitnessRecord, Fin.castSucc_ne_last t', hABf.1]) (by
          unfold trajWeight
          have hr0 : roundSupp (boundaryTraj K AB) 0 = AB.1 := by ext q; simp [roundSupp, boundaryTraj]
          have hrL : roundSupp (boundaryTraj K AB) (Fin.last K) = AB.2 := by ext q; simp [roundSupp, boundaryTraj, h0ne.symm]
          have hint0 : ∑ t ∈ interiorRounds K, (roundSupp (boundaryTraj K AB) t).card = 0 :=
            Finset.sum_eq_zero fun t ht => by
              have : roundSupp (boundaryTraj K AB) t = ∅ := by
                ext q; simp [roundSupp, boundaryTraj, (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2]
              simp [this]
          rw [hr0, hrL, hint0, add_zero]; exact hABf.2.2.1)
        have hbt_cls : cssTrajClass C (P.S₁ ∪ P.S₂) (boundaryTraj K AB) = some C.barLClass := by
          obtain ⟨hker, hcls⟩ := hABf.2.2.2
          have hte : terminalErr (boundaryTraj K AB) = symmDiff AB.1 AB.2 := by
            ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
            have hf : (Finset.univ.filter fun τ : Fin (K + 1) => q ∈ roundSupp (boundaryTraj K AB) τ) =
                (if q ∈ AB.1 then {0} else ∅) ∪ (if q ∈ AB.2 then {Fin.last K} else ∅) := by
              ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, boundaryTraj]
              by_cases hτ0 : τ = 0
              · subst hτ0; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne]
              · by_cases hτL : τ = Fin.last K
                · subst hτL; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne.symm]
                · by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, hτ0, hτL]
            rw [hf]; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, Finset.card_pair h0ne]
          unfold cssTrajClass; rw [hte, dif_pos hker, hcls]
        have hb_info := hst23.2.2 C.barLClass hbt_cls C.barLClass_ne_zeroClass
        have hr0 : roundSupp (boundaryTraj K AB) 0 = AB.1 := by ext q; simp [roundSupp, boundaryTraj]
        have hrL : roundSupp (boundaryTraj K AB) (Fin.last K) = AB.2 := by ext q; simp [roundSupp, boundaryTraj, h0ne.symm]
        rw [hr0, hrL] at hb_info
        refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
        have hp := hmk_props AB s₁ s₂ hAB (Finset.mem_powerset.mp hs₁) (Finset.mem_powerset.mp hs₂)
        rw [hp.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hb_info.2.2.1, hb_info.2.2.2, pow_one]; ring
      · simp only [if_neg h0, if_neg hb]
        refine Finset.sum_eq_zero fun AB hAB => ?_
        exfalso
        have hABf := (Finset.mem_filter.mp hAB).2
        have hst23 := css_stage2_stage3_classification C P hK (Z := boundaryTraj K AB) (by
          rw [← cumSyndromeRecord_eq_noisyWitness_iff C P hK]
          funext t
          by_cases ht : t = Fin.last K
          · subst ht; rw [cumSyndromeRecord_last, noisyWitnessRecord_last]
            have hte : terminalErr (boundaryTraj K AB) = symmDiff AB.1 AB.2 := by
              ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
              have hf : (Finset.univ.filter fun τ : Fin (K + 1) => q ∈ roundSupp (boundaryTraj K AB) τ) =
                  (if q ∈ AB.1 then {0} else ∅) ∪ (if q ∈ AB.2 then {Fin.last K} else ∅) := by
                ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, boundaryTraj]
                by_cases hτ0 : τ = 0
                · subst hτ0; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne]
                · by_cases hτL : τ = Fin.last K
                  · subst hτL; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne.symm]
                  · by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, hτ0, hτL]
              rw [hf]; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, Finset.card_pair h0ne]
            rw [hte, C.syndrome_symmDiff, hABf.1, hABf.2.1, ← C.syndrome_symmDiff,
              symmDiff_eq_union_of_disjoint P.disj_12, C.syndrome_eq_iff_symmDiff_inKer,
              WitnessPartition_symmDiff_12_R]; exact C.minLogical_inKer
          · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
            have hcum : cumErr (boundaryTraj K AB) t'.castSucc = AB.1 := by
              ext q; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
              have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t'.castSucc).filter
                  fun τ => q ∈ roundSupp (boundaryTraj K AB) τ) = if q ∈ AB.1 then {0} else ∅ := by
                ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, roundSupp, boundaryTraj]
                by_cases hτ0 : τ = 0
                · subst hτ0; by_cases h1 : q ∈ AB.1 <;> simp [h1]
                · have hneL : τ ≤ t'.castSucc → τ ≠ Fin.last K := by
                    intro hle hL; rw [hL] at hle
                    have := Fin.le_iff_val_le_val.mp hle
                    simp only [Fin.val_last, Fin.val_castSucc] at this; omega
                  by_cases hle : τ ≤ t'.castSucc
                  · by_cases h1 : q ∈ AB.1 <;> simp [hτ0, hle, hneL hle, h1]
                  · by_cases h1 : q ∈ AB.1 <;> simp [hτ0, hle, h1]
              rw [hf]; by_cases h1 : q ∈ AB.1 <;> simp [h1]
            simp [cumSyndromeRecord, hcum, noisyWitnessRecord, Fin.castSucc_ne_last t', hABf.1]) (by
          unfold trajWeight
          have hr0 : roundSupp (boundaryTraj K AB) 0 = AB.1 := by ext q; simp [roundSupp, boundaryTraj]
          have hrL : roundSupp (boundaryTraj K AB) (Fin.last K) = AB.2 := by ext q; simp [roundSupp, boundaryTraj, h0ne.symm]
          have hint0 : ∑ t ∈ interiorRounds K, (roundSupp (boundaryTraj K AB) t).card = 0 :=
            Finset.sum_eq_zero fun t ht => by
              have : roundSupp (boundaryTraj K AB) t = ∅ := by
                ext q; simp [roundSupp, boundaryTraj, (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2]
              simp [this]
          rw [hr0, hrL, hint0, add_zero]; exact hABf.2.2.1)
        have hbt_cls : cssTrajClass C (P.S₁ ∪ P.S₂) (boundaryTraj K AB) = some ℓ := by
          obtain ⟨hker, hcls⟩ := hABf.2.2.2
          have hte : terminalErr (boundaryTraj K AB) = symmDiff AB.1 AB.2 := by
            ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
            have hf : (Finset.univ.filter fun τ : Fin (K + 1) => q ∈ roundSupp (boundaryTraj K AB) τ) =
                (if q ∈ AB.1 then {0} else ∅) ∪ (if q ∈ AB.2 then {Fin.last K} else ∅) := by
              ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, boundaryTraj]
              by_cases hτ0 : τ = 0
              · subst hτ0; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne]
              · by_cases hτL : τ = Fin.last K
                · subst hτL; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, h0ne.symm]
                · by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, hτ0, hτL]
            rw [hf]; by_cases h1 : q ∈ AB.1 <;> by_cases h2 : q ∈ AB.2 <;> simp [h1, h2, Finset.card_pair h0ne]
          unfold cssTrajClass; rw [hte, dif_pos hker, hcls]
        exact hb (hst23.2.2 ℓ hbt_cls h0).1
  -- Exact polynomial identification of the unweighted sum over `S_ro` (`Q_ro_corr` if `ℓ = barLClass`, else `0`)
  have hRo_poly : ∀ v : ℝ,
      (∑ Zζ ∈ S_ro, (∏ t : Fin (K + 1), lam (Zζ.2 t)) *
        (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
        v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card) =
      (if ℓ = C.barLClass then Q_ro_corr C P K lam v else 0) := by
    intro v
    by_cases hb : ℓ = C.barLClass
    · subst hb; simp only [↓reduceIte]; unfold Q_ro_corr
      -- Bijection `(S, ζ) ↦ (totalTraj S ζ, ζ)` from `∑_{S ∈ weightMMinChains} {ζ | ∀ t, ζ t ⊆ roundSupp S t}` to `S_ro`!
      let IdxRo : Finset ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) :=
        (weightMMinChains C P K).biUnion fun S =>
          (Finset.univ.filter fun ζ : Fin (K + 1) → Finset (Fin n) =>
            ∀ t : Fin (K + 1), ζ t ⊆ roundSupp S t).image fun ζ => (S, ζ)
      let φ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) →
          (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) :=
        fun Sζ => (totalTraj Sζ.1 Sζ.2, Sζ.2)
      have hS_ro_eq : S_ro = IdxRo.image φ := by
        ext Zζ
        constructor
        · intro hZζ
          simp only [S_ro, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZζ
          rcases hZζ with ⟨⟨hsyn, _⟩, hadm, hw, hfl⟩
          set S := totalTraj Zζ.1 Zζ.2
          have hm_le := card_ge_halfDist_of_syndrome_R C P hsyn
          have hte_le : (terminalErr S).card ≤ trajWeight S := by
            have hsub : terminalErr S ⊆ (roundSupp S 0 ∪ roundSupp S (Fin.last K)) ∪
                (interiorRounds K).biUnion (roundSupp S) := by
              intro q hq
              simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              have hne : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp S t).Nonempty := by
                by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hq
              rcases hne with ⟨t, ht⟩
              have hqt := (Finset.mem_filter.mp ht).2
              by_cases ht0 : t = 0
              · subst ht0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqt)
              · by_cases htL : t = Fin.last K
                · subst htL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqt)
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, by simp [interiorRounds, ht0, htL], hqt⟩)
            calc (terminalErr S).card
                ≤ ((roundSupp S 0 ∪ roundSupp S (Fin.last K)) ∪ (interiorRounds K).biUnion (roundSupp S)).card :=
                  Finset.card_le_card hsub
              _ ≤ (roundSupp S 0 ∪ roundSupp S (Fin.last K)).card + ((interiorRounds K).biUnion (roundSupp S)).card :=
                  Finset.card_union_le _ _
              _ ≤ trajWeight S := by unfold trajWeight; gcongr; exact Finset.card_biUnion_le
          have hexcl : trajWeight S ≤ trajWeight Zζ.1 + bgWeight Zζ.2 := deadtime_exclusivity_ineq hK hadm Zζ.2
          have hS_w : trajWeight S = C.halfDist := by omega
          have hS_te : (terminalErr S).card = trajWeight S := by omega
          obtain ⟨hS_adm, hζ_sub, _⟩ := weightM_combined_decomp hK
            (show (terminalErr (totalTraj Zζ.1 Zζ.2)).card = trajWeight (totalTraj Zζ.1 Zζ.2) from hS_te)
            (show trajWeight (totalTraj Zζ.1 Zζ.2) = trajWeight Zζ.1 + bgWeight Zζ.2 by dsimp only [S] at hS_w; omega)
          have hS_mem : S ∈ weightMMinChains C P K := by
            simp only [weightMMinChains, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hS_adm, hS_w, hsyn, hfl⟩
          refine Finset.mem_image.mpr ⟨(S, Zζ.2), ?_, ?_⟩
          · exact Finset.mem_biUnion.mpr ⟨S, hS_mem, Finset.mem_image.mpr
              ⟨Zζ.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hζ_sub⟩, rfl⟩⟩
          · exact Prod.ext (totalTraj_involutive Zζ.1 Zζ.2) rfl
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨⟨S, ζ⟩, hIdx, rfl⟩
          rcases Finset.mem_biUnion.mp hIdx with ⟨S', hS', h1⟩
          rcases Finset.mem_image.mp h1 with ⟨ζ', hζ', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hS_m := (Finset.mem_filter.mp hS').2
          have hζ_sub : ∀ t, ζ' t ⊆ roundSupp S' t := (Finset.mem_filter.mp hζ').2
          have hstr := weightM_traj_structure C P hK hS_m.1 hS_m.2.1 hS_m.2.2.1
          have htot : totalTraj (totalTraj S' ζ') ζ' = S' := totalTraj_involutive S' ζ'
          have hZr : ∀ t, roundSupp (totalTraj S' ζ') t = roundSupp S' t \ ζ' t := by
            intro t; rw [roundSupp_totalTraj]; ext q; rw [Finset.mem_symmDiff, Finset.mem_sdiff]
            by_cases h : q ∈ ζ' t
            · simp [h, hζ_sub t h]
            · simp [h]
          have hZ_adm : isCSSDeadTimeTraj (totalTraj S' ζ') := by
            intro q
            have hws_sub : wordSupport (totalTraj S' ζ' q) ⊆ wordSupport (S' q) := by
              intro t ht; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              have hq : q ∈ roundSupp (totalTraj S' ζ') t := by simpa [roundSupp] using ht
              rw [hZr t, Finset.mem_sdiff] at hq
              simpa [roundSupp] using hq.1
            have h1 := hS_m.1 q
            have hle1 : (wordSupport (S' q)).card ≤ 1 := by
              rcases h1 with h0 | h1' | h2
              · rw [h0]; simp
              · omega
              · exfalso
                have h0in : (0 : Fin (K + 1)) ∈ wordSupport (S' q) := by rw [h2]; simp
                have hLin : Fin.last K ∈ wordSupport (S' q) := by rw [h2]; simp
                have hq0 : q ∈ roundSupp S' 0 := by simpa [wordSupport, roundSupp] using h0in
                have hqL : q ∈ roundSupp S' (Fin.last K) := by simpa [wordSupport, roundSupp] using hLin
                have : q ∈ roundSupp S' 0 ∩ roundSupp S' (Fin.last K) := Finset.mem_inter.mpr ⟨hq0, hqL⟩
                rw [hstr.2.1] at this; exact Finset.notMem_empty q this
            have hZ_le1 : (wordSupport (totalTraj S' ζ' q)).card ≤ 1 := le_trans (Finset.card_le_card hws_sub) hle1
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hZ_le1 with h0 | h1'
            · exact Or.inl (Finset.card_eq_zero.mp h0)
            · exact Or.inr (Or.inl h1')
          have hdisj_S0L : Disjoint (roundSupp S' 0) (roundSupp S' (Fin.last K)) :=
            Finset.disjoint_iff_inter_eq_empty.mpr hstr.2.1
          have hw_sum : trajWeight (totalTraj S' ζ') + bgWeight ζ' = C.halfDist := by
            unfold trajWeight bgWeight
            have huniv : (Finset.univ : Finset (Fin (K + 1))) =
                insert 0 (insert (Fin.last K) (interiorRounds K)) := by
              ext t; simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter,
                true_and, true_iff]; tauto
            have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by simp [interiorRounds, h0ne]
            have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
            rw [huniv, Finset.sum_insert hnot0, Finset.sum_insert hnotL]
            have hdisj_Z : Disjoint (roundSupp S' 0 \ ζ' 0) (roundSupp S' (Fin.last K) \ ζ' (Fin.last K)) :=
              Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_S0L
            rw [hZr 0, hZr (Fin.last K), Finset.card_union_of_disjoint hdisj_Z,
              Finset.card_sdiff_of_subset (hζ_sub 0), Finset.card_sdiff_of_subset (hζ_sub (Fin.last K))]
            have hint_add : (∑ t ∈ interiorRounds K, (roundSupp (totalTraj S' ζ') t).card) +
                (∑ t ∈ interiorRounds K, (ζ' t).card) = ∑ t ∈ interiorRounds K, (roundSupp S' t).card := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [hZr t, Finset.card_sdiff_of_subset (hζ_sub t)]
              have := Finset.card_le_card (hζ_sub t); omega
            have h0L_le : (ζ' 0).card ≤ (roundSupp S' 0).card ∧ (ζ' (Fin.last K)).card ≤ (roundSupp S' (Fin.last K)).card :=
              ⟨Finset.card_le_card (hζ_sub 0), Finset.card_le_card (hζ_sub (Fin.last K))⟩
            have hSw := hS_m.2.1; unfold trajWeight at hSw
            rw [Finset.card_union_of_disjoint hdisj_S0L] at hSw
            omega
          have hcls : cssTrajClass C (P.S₁ ∪ P.S₂) S' = some C.barLClass := by
            simpa [noisyRefCorr_witness] using hstr.2.2.2.1
          simp only [S_ro, T_all, Finset.mem_filter, Finset.mem_univ, true_and, φ, htot]
          exact ⟨⟨hS_m.2.2.1, hcls⟩, hZ_adm, hw_sum, hS_m.2.2.2⟩
      have hinj_φ : Set.InjOn φ IdxRo := by
        intro ⟨S₁, ζ₁⟩ _ ⟨S₂, ζ₂⟩ _ heq
        have hζ : ζ₁ = ζ₂ := congrArg Prod.snd heq
        subst hζ
        have hS : S₁ = S₂ := by
          have := congrArg (fun p => totalTraj p.1 ζ₁) heq
          simpa [φ, totalTraj_involutive] using this
        exact Prod.ext hS rfl
      rw [hS_ro_eq, Finset.sum_image hinj_φ]
      dsimp only [IdxRo]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
        refine Finset.sum_congr rfl fun ζ hζ => ?_
        have hS_m := (Finset.mem_filter.mp hS).2
        have hζ_sub : ∀ t, ζ t ⊆ roundSupp S t := (Finset.mem_filter.mp hζ).2
        have hstr := weightM_traj_structure C P hK hS_m.1 hS_m.2.1 hS_m.2.2.1
        have hdisj_S0L : Disjoint (roundSupp S 0) (roundSupp S (Fin.last K)) :=
          Finset.disjoint_iff_inter_eq_empty.mpr hstr.2.1
        have hZ0 : roundSupp (totalTraj S ζ) 0 = roundSupp S 0 \ ζ 0 := by
          rw [roundSupp_totalTraj]; ext q; rw [Finset.mem_symmDiff, Finset.mem_sdiff]
          by_cases h : q ∈ ζ 0
          · simp [h, hζ_sub 0 h]
          · simp [h]
        have hZL : roundSupp (totalTraj S ζ) (Fin.last K) = roundSupp S (Fin.last K) \ ζ (Fin.last K) := by
          rw [roundSupp_totalTraj]; ext q; rw [Finset.mem_symmDiff, Finset.mem_sdiff]
          by_cases h : q ∈ ζ (Fin.last K)
          · simp [h, hζ_sub (Fin.last K) h]
          · simp [h]
        have hdisj_Z : Disjoint (roundSupp S 0 \ ζ 0) (roundSupp S (Fin.last K) \ ζ (Fin.last K)) :=
          Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_S0L
        dsimp only [φ]
        rw [hZ0, hZL, Finset.disjoint_iff_inter_eq_empty.mp hdisj_Z, Finset.card_empty, pow_zero, mul_one,
          symmDiff_eq_union_of_disjoint hdisj_Z, Finset.card_union_of_disjoint hdisj_Z]
      · intro S₁ _ S₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    · simp only [if_neg hb]
      refine Finset.sum_eq_zero fun Zζ hZζ => ?_
      exfalso
      simp only [S_ro, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZζ
      rcases hZζ with ⟨⟨hsyn, hcls⟩, hadm, hw, _⟩
      set S := totalTraj Zζ.1 Zζ.2
      have hm_le := card_ge_halfDist_of_syndrome_R C P hsyn
      have hte_le : (terminalErr S).card ≤ trajWeight S := by
        have hsub : terminalErr S ⊆ (roundSupp S 0 ∪ roundSupp S (Fin.last K)) ∪
            (interiorRounds K).biUnion (roundSupp S) := by
          intro q hq
          simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hne : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp S t).Nonempty := by
            by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hq
          rcases hne with ⟨t, ht⟩
          have hqt := (Finset.mem_filter.mp ht).2
          by_cases ht0 : t = 0
          · subst ht0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqt)
          · by_cases htL : t = Fin.last K
            · subst htL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqt)
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, by simp [interiorRounds, ht0, htL], hqt⟩)
        calc (terminalErr S).card
            ≤ ((roundSupp S 0 ∪ roundSupp S (Fin.last K)) ∪ (interiorRounds K).biUnion (roundSupp S)).card :=
              Finset.card_le_card hsub
          _ ≤ (roundSupp S 0 ∪ roundSupp S (Fin.last K)).card + ((interiorRounds K).biUnion (roundSupp S)).card :=
              Finset.card_union_le _ _
          _ ≤ trajWeight S := by unfold trajWeight; gcongr; exact Finset.card_biUnion_le
      have hexcl : trajWeight S ≤ trajWeight Zζ.1 + bgWeight Zζ.2 := deadtime_exclusivity_ineq hK hadm Zζ.2
      have hS_w : trajWeight S = C.halfDist := by omega
      have hS_te : (terminalErr S).card = trajWeight S := by omega
      obtain ⟨hS_adm, _, _⟩ := weightM_combined_decomp hK
        (show (terminalErr (totalTraj Zζ.1 Zζ.2)).card = trajWeight (totalTraj Zζ.1 Zζ.2) from hS_te)
        (show trajWeight (totalTraj Zζ.1 Zζ.2) = trajWeight Zζ.1 + bgWeight Zζ.2 by dsimp only [S] at hS_w; omega)
      have hstr := weightM_traj_structure C P hK hS_adm hS_w hsyn
      have hcls' : cssTrajClass C (P.S₁ ∪ P.S₂) S = some C.barLClass := by
        simpa [noisyRefCorr_witness] using hstr.2.2.2.1
      exact hb (Option.some.inj (hcls.symm.trans hcls'))
  -- Remainder bound on `S_rem`
  have hS_rem_le : ∀ {p' v' q' : ℝ}, 0 < p' → p' ≤ 1 → ((K : ℝ) + 1) * p' ≤ 1 →
      0 ≤ v' → v' ≤ 1 → 0 ≤ q' → q' ≤ 1 →
      (∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p' ^ s'.card ≤ 1) →
      (∑ Zζ ∈ S_rem, multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
        bgSeqProb (bgStepProb lam p') Zζ.2 *
        noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p' ^ (C.halfDist + 1) ≤
      (S_rem.card : ℝ) * M_lam ^ (K + 1) * (p' + q' + q' * (q' ^ (K * muMin C P) / p')) := by
    intro p' v' q' hp'0 hp'1 hp'K hv'0 hv'1 hq'0 hq'1 hsum1
    have hpm1_pos : 0 < p' ^ (C.halfDist + 1) := pow_pos hp'0 _
    rw [Finset.sum_div]
    calc _ ≤ ∑ _Zζ ∈ S_rem, M_lam ^ (K + 1) * (p' + q' + q' * (q' ^ (K * muMin C P) / p')) := by
          refine Finset.sum_le_sum fun Zζ hZζ => ?_
          have hT := (Finset.mem_sdiff.mp hZζ).1
          have hnot := (Finset.mem_sdiff.mp hZζ).2
          have hsyn := (Finset.mem_filter.mp hT).2.1
          by_cases hadm : isCSSDeadTimeTraj Zζ.1
          · have hge_m : C.halfDist ≤ trajWeight Zζ.1 + bgWeight Zζ.2 :=
              le_trans (card_ge_halfDist_of_syndrome_R C P hsyn) (card_terminalErr_totalTraj_le hK hadm Zζ.2)
            have hmw := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zζ.1
            have hmw_nn := multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zζ.1
            have hbg := bgSeqProb_le_pow hlam_nn (le_of_lt hp'0) hsum1 Zζ.2
            have hbg_nn : 0 ≤ bgSeqProb (bgStepProb lam p') Zζ.2 :=
              Finset.prod_nonneg fun _ _ => bgStepProb_nonneg hlam_nn (le_of_lt hp'0) hsum1 _
            have hprod : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 * bgSeqProb (bgStepProb lam p') Zζ.2 ≤
                M_lam ^ (K + 1) * p' ^ (trajWeight Zζ.1 + bgWeight Zζ.2) := by
              have h1 := mul_le_mul hmw hbg hbg_nn (pow_nonneg (le_of_lt hp'0) _)
              have h2 : p' ^ trajWeight Zζ.1 * (M_lam ^ (K + 1) * p' ^ bgWeight Zζ.2) =
                  M_lam ^ (K + 1) * p' ^ (trajWeight Zζ.1 + bgWeight Zζ.2) := by rw [pow_add]; ring
              rwa [h2] at h1
            have hro_nn := noisyReadoutProb_nonneg hq'0 hq'1 (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar
            have hro1 := noisyReadoutProb_le_one hq'0 hq'1 (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar
            rcases lt_or_eq_of_le hge_m with hgt_m | heq_m
            · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hgt_m) with hge_m2 | heq_m1
              · have hnum : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 * bgSeqProb (bgStepProb lam p') Zζ.2 *
                    noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar ≤
                    M_lam ^ (K + 1) * p' ^ (C.halfDist + 2) :=
                  le_trans (mul_le_of_le_one_right (mul_nonneg hmw_nn hbg_nn) hro1)
                    (le_trans hprod (mul_le_mul_of_nonneg_left
                      (pow_le_pow_of_le_one (le_of_lt hp'0) hp'1 hge_m2) (pow_nonneg (le_of_lt hM_pos) _)))
                have hdiv : M_lam ^ (K + 1) * p' ^ (C.halfDist + 2) / p' ^ (C.halfDist + 1) = M_lam ^ (K + 1) * p' := by
                  rw [div_eq_iff (ne_of_gt hpm1_pos)]; ring
                calc _ ≤ M_lam ^ (K + 1) * p' ^ (C.halfDist + 2) / p' ^ (C.halfDist + 1) :=
                      div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                  _ = M_lam ^ (K + 1) * p' := hdiv
                  _ ≤ M_lam ^ (K + 1) * (p' + q' + q' * (q' ^ (K * muMin C P) / p')) := by
                      have hnn : 0 ≤ q' * (q' ^ (K * muMin C P) / p') := by positivity
                      exact mul_le_mul_of_nonneg_left (by linarith only [hq'0, hnn]) (pow_nonneg (le_of_lt hM_pos) _)
              · have hfl_ne : interFlipCount (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar ≠ 0 := by
                  intro hfl0; apply hnot; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hadm, heq_m1.symm, hfl0⟩)
                have hfl1 : 1 ≤ interFlipCount (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar := by omega
                have hro_q : noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar ≤ q' := by
                  unfold noisyReadoutProb; split_ifs
                  · have h1 := pow_le_pow_of_le_one hq'0 hq'1 hfl1; rw [pow_one] at h1
                    exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _)
                      (pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith only [hq'0]))) h1
                  · exact hq'0
                rw [← heq_m1] at hprod
                have hnum := mul_le_mul hprod hro_q hro_nn (mul_nonneg (pow_nonneg (le_of_lt hM_pos) _) (le_of_lt hpm1_pos))
                have hdiv : M_lam ^ (K + 1) * p' ^ (C.halfDist + 1) * q' / p' ^ (C.halfDist + 1) = M_lam ^ (K + 1) * q' := by
                  field_simp [ne_of_gt hpm1_pos]
                calc _ ≤ _ := div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                  _ = M_lam ^ (K + 1) * q' := hdiv
                  _ ≤ M_lam ^ (K + 1) * (p' + q' + q' * (q' ^ (K * muMin C P) / p')) := by
                      have hnn : 0 ≤ q' * (q' ^ (K * muMin C P) / p') := by positivity
                      exact mul_le_mul_of_nonneg_left (by linarith only [hp'0, hnn]) (pow_nonneg (le_of_lt hM_pos) _)
            · set S := totalTraj Zζ.1 Zζ.2
              have hte_le : (terminalErr S).card ≤ trajWeight S := by
                have hsub : terminalErr S ⊆ (roundSupp S 0 ∪ roundSupp S (Fin.last K)) ∪
                    (interiorRounds K).biUnion (roundSupp S) := by
                  intro q hq
                  simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  have hne : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp S t).Nonempty := by
                    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hq
                  rcases hne with ⟨t, ht⟩
                  have hqt := (Finset.mem_filter.mp ht).2
                  by_cases ht0 : t = 0
                  · subst ht0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqt)
                  · by_cases htL : t = Fin.last K
                    · subst htL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqt)
                    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, by simp [interiorRounds, ht0, htL], hqt⟩)
                calc (terminalErr S).card
                    ≤ ((roundSupp S 0 ∪ roundSupp S (Fin.last K)) ∪ (interiorRounds K).biUnion (roundSupp S)).card :=
                      Finset.card_le_card hsub
                  _ ≤ (roundSupp S 0 ∪ roundSupp S (Fin.last K)).card + ((interiorRounds K).biUnion (roundSupp S)).card :=
                      Finset.card_union_le _ _
                  _ ≤ trajWeight S := by unfold trajWeight; gcongr; exact Finset.card_biUnion_le
              have hm_le := card_ge_halfDist_of_syndrome_R C P hsyn
              have hexcl : trajWeight S ≤ trajWeight Zζ.1 + bgWeight Zζ.2 := deadtime_exclusivity_ineq hK hadm Zζ.2
              have hS_w : trajWeight S = C.halfDist := by omega
              have hS_te : (terminalErr S).card = trajWeight S := by omega
              obtain ⟨hS_adm, _, _⟩ := weightM_combined_decomp hK
                (show (terminalErr (totalTraj Zζ.1 Zζ.2)).card = trajWeight (totalTraj Zζ.1 Zζ.2) from hS_te)
                (show trajWeight (totalTraj Zζ.1 Zζ.2) = trajWeight Zζ.1 + bgWeight Zζ.2 by dsimp only [S] at hS_w; omega)
              have hfl_ge := (weightM_traj_structure C P hK hS_adm hS_w hsyn).2.2.2.2
              have hfl_ne : interFlipCount (cumSyndromeRecord C S) yStar ≠ K * muMin C P := by
                intro hf; apply hnot; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hadm, heq_m.symm, hf⟩)
              have hfl_gt : K * muMin C P + 1 ≤ interFlipCount (cumSyndromeRecord C S) yStar := by
                dsimp only [S, yStar] at hfl_ne ⊢; omega
              have hro_q : noisyReadoutProb q' (cumSyndromeRecord C S) yStar ≤ q' * q' ^ (K * muMin C P) := by
                unfold noisyReadoutProb; split_ifs
                · have h1 := pow_le_pow_of_le_one hq'0 hq'1 hfl_gt; rw [pow_succ'] at h1
                  exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _)
                    (pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith only [hq'0]))) h1
                · positivity
              rw [← heq_m] at hprod
              have hnum := mul_le_mul hprod hro_q hro_nn
                (mul_nonneg (pow_nonneg (le_of_lt hM_pos) _) (pow_nonneg (le_of_lt hp'0) _))
              have hdiv : M_lam ^ (K + 1) * p' ^ C.halfDist * (q' * q' ^ (K * muMin C P)) / p' ^ (C.halfDist + 1) =
                  M_lam ^ (K + 1) * (q' * (q' ^ (K * muMin C P) / p')) := by
                have hne1 : p' ≠ 0 := ne_of_gt hp'0
                rw [div_eq_iff (ne_of_gt hpm1_pos), pow_succ p']
                have hc : (q' ^ (K * muMin C P) / p') * p' = q' ^ (K * muMin C P) := div_mul_cancel₀ _ hne1
                linear_combination -M_lam ^ (K + 1) * q' * p' ^ C.halfDist * hc
              calc _ ≤ _ := div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                _ = M_lam ^ (K + 1) * (q' * (q' ^ (K * muMin C P) / p')) := hdiv
                _ ≤ M_lam ^ (K + 1) * (p' + q' + q' * (q' ^ (K * muMin C P) / p')) :=
                    mul_le_mul_of_nonneg_left (by linarith only [hp'0, hq'0]) (pow_nonneg (le_of_lt hM_pos) _)
          · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p' v' hadm, zero_mul, zero_mul, zero_div]
            positivity
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Combine uniform factor convergence on `S_id`, `S_ro`, and vanishing remainder on `S_rem`
  have hbg0_tend : Tendsto (fun j => bgStepProb lam (p j) ∅) atTop (𝓝 1) := by
    have hsum_t : Tendsto (fun j => ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        lam s' * p j ^ s'.card) atTop (𝓝 0) := by
      have h0 : ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (0 : ℝ) = 0 := by simp
      rw [← h0]
      refine tendsto_finsetSum _ fun s' hs' => ?_
      have hne : s' ≠ ∅ := (Finset.mem_erase.mp hs').1
      have hpos : 0 < s'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hpow0 : Tendsto (fun j => p j ^ s'.card) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : s'.card ≠ 0)] using hp_zero.pow s'.card
      simpa using (tendsto_const_nhds (x := lam s')).mul hpow0
    have heq : (fun j => bgStepProb lam (p j) ∅) =
        fun j => 1 - ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p j ^ s'.card := by
      funext j; simp [bgStepProb]
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum_t
  have hsm : ∀ᶠ j in atTop, p j ≤ 1 ∧ ((K : ℝ) + 1) * p j ≤ 1 ∧ q j ≤ 1 ∧
      ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p j ^ s'.card ≤ 1 := by
    have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
    have h2 : ∀ᶠ j in atTop, q j < 1 := (tendsto_order.mp hq_zero).2 1 (by norm_num)
    have h3 : ∀ᶠ j in atTop, (0 : ℝ) < bgStepProb lam (p j) ∅ := (tendsto_order.mp hbg0_tend).1 0 (by norm_num)
    filter_upwards [hp_pos, h1, h2, h3] with j hpj hj1 hj2 hj3
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
    have h1' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj1
    simp only [bgStepProb, ↓reduceIte] at hj3
    exact ⟨by nlinarith only [hpj, h1', hK1], by linarith only [h1'], le_of_lt hj2, by linarith only [hj3]⟩
  have hrem_sm : ∀ᶠ j in atTop,
      (S_rem.card : ℝ) * M_lam ^ (K + 1) * (p j + q j + q j * (q j ^ (K * muMin C P) / p j)) < ε / 3 := by
    have ht : Tendsto (fun j => (S_rem.card : ℝ) * M_lam ^ (K + 1) *
        (p j + q j + q j * (q j ^ (K * muMin C P) / p j))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (S_rem.card : ℝ) * M_lam ^ (K + 1))).mul
        ((hp_zero.add hq_zero).add (hq_zero.mul hkap))
    exact (tendsto_order.mp ht).2 (ε / 3) (by positivity)
  have hid_fac_tend : Tendsto (fun j =>
      (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun j => (1 - ((K : ℝ) + 1) * p j) ^ n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (K : ℝ) + 1)).mul hp_zero)).pow n
    have h2 : Tendsto (fun j => (bgStepProb lam (p j) ∅) ^ (K + 1)) atTop (𝓝 1) := by
      simpa using hbg0_tend.pow (K + 1)
    have h3 : Tendsto (fun j => (1 - q j) ^ (K * r)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).pow (K * r)
    simpa using (h1.mul h2).mul h3
  have hid_sm : ∀ᶠ j in atTop,
      (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r)) *
        ((S_id.card : ℝ) * M_lam ^ (K + 1) + 1) < ε / 3 := by
    have ht : Tendsto (fun j =>
        (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r)) *
          ((S_id.card : ℝ) * M_lam ^ (K + 1) + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid_fac_tend).mul
        (tendsto_const_nhds (x := (S_id.card : ℝ) * M_lam ^ (K + 1) + 1))
    exact (tendsto_order.mp ht).2 (ε / 3) (by positivity)
  have hro_kap_tend : Tendsto (fun j =>
      (q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)) atTop (𝓝 κ) := by
    have hqpow : Tendsto (fun j => (1 - q j) ^ (K * r - K * muMin C P)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).pow (K * r - K * muMin C P)
    simpa using hkap.mul hqpow
  have hro_low_tend : Tendsto (fun j =>
      (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j => (1 - ((K : ℝ) + 1) * p j) ^ n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (K : ℝ) + 1)).mul hp_zero)).pow n
    have h2 : Tendsto (fun j => (bgStepProb lam (p j) ∅) ^ (K + 1)) atTop (𝓝 1) := by
      simpa using hbg0_tend.pow (K + 1)
    simpa using h1.mul h2
  have hro_sm : ∀ᶠ j in atTop,
      (|(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P) - κ| +
        |(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)| *
          (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1))) *
        ((S_ro.card : ℝ) * M_lam ^ (K + 1) + 1) < ε / 3 := by
    have ht1 : Tendsto (fun j =>
        |(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P) - κ|) atTop (𝓝 0) := by
      simpa using (hro_kap_tend.sub (tendsto_const_nhds (x := κ))).abs
    have ht2 : Tendsto (fun j =>
        |(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)| *
          (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1))) atTop (𝓝 0) := by
      simpa using hro_kap_tend.abs.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hro_low_tend)
    have ht := (ht1.add ht2).mul (tendsto_const_nhds (x := (S_ro.card : ℝ) * M_lam ^ (K + 1) + 1))
    simp only [add_zero, zero_mul] at ht
    exact (tendsto_order.mp ht).2 (ε / 3) (by positivity)
  filter_upwards [hp_pos, hq_nn, hsm, hrem_sm, hid_sm, hro_sm]
    with j hpj hqj0 ⟨hpj1, hpjK, hqj1, hsum1⟩ hre hid_e hro_e
  intro v hv
  have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
  have hbg0_nn : 0 ≤ bgStepProb lam (p j) ∅ := bgStepProb_nonneg hlam_nn (le_of_lt hpj) hsum1 ∅
  have hbg0_le1 : bgStepProb lam (p j) ∅ ≤ 1 := by
    unfold bgStepProb; rw [if_pos rfl]
    have hnn : 0 ≤ ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p j ^ s'.card :=
      Finset.sum_nonneg fun s' _ => mul_nonneg (hlam_nn s') (pow_nonneg (le_of_lt hpj) _)
    linarith only [hnn]
  have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p j := by linarith only [hpjK]
  have hpv_nn : 0 ≤ p j * v := mul_nonneg (le_of_lt hpj) hv.1
  have ha0v : 0 ≤ 1 - ((K : ℝ) + 1) * p j + p j * v := by linarith only [ha0, hpv_nn]
  have ha1v : 1 - ((K : ℝ) + 1) * p j + p j * v ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
    have hpv1 : p j * v ≤ p j := mul_le_of_le_one_right (le_of_lt hpj) hv.2
    have hKp : p j ≤ ((K : ℝ) + 1) * p j := by nlinarith only [hpj, hK1]
    linarith only [hpv1, hKp]
  -- Split `T_all` into `S_id ⊔ S_ro ⊔ S_rem`
  have hsplit_T :
      combinedJointMass C P K (p j) v (q j) (bgStepProb lam (p j)) yStar ℓ / p j ^ (C.halfDist + 1) =
      (∑ Zζ ∈ S_id, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) +
      (∑ Zζ ∈ S_ro, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) +
      (∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) := by
    unfold combinedJointMass
    rw [hT_eq, ← add_div, ← add_div]; congr 1
    rw [← Finset.sum_union hdisj_id_ro]
    dsimp only [S_rem]
    rw [add_comm (∑ Zζ ∈ S_id ∪ S_ro, _), Finset.sum_sdiff hsub_T]
  -- Bound each of the 3 pieces by `< ε / 3`
  have hterm_bd : ∀ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
      0 ≤ (∏ t : Fin (K + 1), lam (Zζ.2 t)) *
        (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
        v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card ∧
      (∏ t : Fin (K + 1), lam (Zζ.2 t)) *
        (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
        v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card ≤ M_lam ^ (K + 1) := by
    intro Zζ
    have hprod_nn : 0 ≤ ∏ t : Fin (K + 1), lam (Zζ.2 t) := Finset.prod_nonneg fun _ _ => hlam_nn _
    have hprod_le : ∏ t : Fin (K + 1), lam (Zζ.2 t) ≤ M_lam ^ (K + 1) := by
      calc ∏ t : Fin (K + 1), lam (Zζ.2 t)
          ≤ ∏ _t : Fin (K + 1), M_lam := Finset.prod_le_prod (fun _ _ => hlam_nn _)
            (fun t _ => le_trans (Finset.single_le_sum (fun s _ => hlam_nn s) (Finset.mem_univ _)) (le_max_right _ _))
        _ = M_lam ^ (K + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith only [hv.1])
    have h2 : v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card ≤ 1 := pow_le_one₀ hv.1 hv.2
    exact ⟨mul_nonneg (mul_nonneg hprod_nn (pow_nonneg (sub_nonneg.mpr hv.2) _)) (pow_nonneg hv.1 _),
      le_trans (mul_le_of_le_one_right (mul_nonneg hprod_nn (pow_nonneg (sub_nonneg.mpr hv.2) _)) h2)
        (le_trans (mul_le_of_le_one_right hprod_nn h1) hprod_le)⟩
  have hlow_fac : ∀ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
      (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) ≤
      (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zζ.1) *
        (bgStepProb lam (p j) ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card ∧
      (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zζ.1) *
        (bgStepProb lam (p j) ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card ≤ 1 := by
    intro Zζ
    have hKp_nn : 0 ≤ ((K : ℝ) + 1) * p j := by positivity
    have h1 : (1 - ((K : ℝ) + 1) * p j) ^ n ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zζ.1) :=
      le_trans (pow_le_pow_of_le_one ha0 (by linarith only [hKp_nn]) (Nat.sub_le n _))
        (pow_le_pow_left₀ ha0 (by linarith only [hpv_nn]) _)
    have h2 : (bgStepProb lam (p j) ∅) ^ (K + 1) ≤
        (bgStepProb lam (p j) ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card :=
      pow_le_pow_of_le_one hbg0_nn hbg0_le1
        (by simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅))
    exact ⟨mul_le_mul h1 h2 (pow_nonneg hbg0_nn _) (pow_nonneg ha0v _),
      le_trans (mul_le_of_le_one_right (pow_nonneg ha0v _) (pow_le_one₀ hbg0_nn hbg0_le1))
        (pow_le_one₀ ha0v ha1v)⟩
  have hId_err :
      |(∑ Zζ ∈ S_id, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) -
        (if ℓ = C.zeroClass then P0_corr C P lam v
         else if ℓ = C.barLClass then PL_corr C P lam v else 0)| < ε / 3 := by
    rw [← hId_poly v, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ Zζ ∈ S_id, |(multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
            noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) -
            (∏ t : Fin (K + 1), lam (Zζ.2 t)) *
              (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
              v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Zζ ∈ S_id, (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) *
            (1 - q j) ^ (K * r)) * M_lam ^ (K + 1) := by
          refine Finset.sum_le_sum fun Zζ hZζ => ?_
          rw [hS_id_sum hpj Zζ hZζ]
          set f := (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zζ.1) *
            (bgStepProb lam (p j) ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card *
            (1 - q j) ^ (K * r)
          set term := (∏ t : Fin (K + 1), lam (Zζ.2 t)) *
            (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
            v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card
          have hfl := hlow_fac Zζ; have htb := hterm_bd Zζ
          have hf_lo : (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r) ≤ f :=
            mul_le_mul_of_nonneg_right hfl.1 (pow_nonneg (sub_nonneg.mpr hqj1) _)
          have hf_hi : f ≤ 1 := le_trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha0v _) (pow_nonneg hbg0_nn _))
            (pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith only [hqj0]))) hfl.2
          rw [show f * term - term = (f - 1) * term by ring, abs_mul, abs_of_nonpos (by linarith only [hf_hi]),
            abs_of_nonneg htb.1]
          exact mul_le_mul (by linarith only [hf_lo]) htb.2 htb.1 (by linarith only [hf_lo, hf_hi])
      _ = (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r)) *
            ((S_id.card : ℝ) * M_lam ^ (K + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < ε / 3 := by
          have hKp_nn : 0 ≤ ((K : ℝ) + 1) * p j := by positivity
          have h1 : 0 ≤ 1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r) := by
            have ha := pow_le_one₀ ha0 (by linarith only [hKp_nn]) (n := n)
            have hb := pow_le_one₀ hbg0_nn hbg0_le1 (n := K + 1)
            have hc := pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith only [hqj0]) (n := K * r)
            have hab := le_trans (mul_le_of_le_one_right (pow_nonneg ha0 _) hb) ha
            have habc := le_trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hbg0_nn _)) hc) hab
            linarith only [habc]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right zero_le_one) h1) hid_e
  have hRo_err :
      |(∑ Zζ ∈ S_ro, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) -
        κ * (if ℓ = C.barLClass then Q_ro_corr C P K lam v else 0)| < ε / 3 := by
    rw [← hRo_poly v, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    set c_j := (q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)
    calc _ ≤ ∑ Zζ ∈ S_ro, |(multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
            noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) -
            κ * ((∏ t : Fin (K + 1), lam (Zζ.2 t)) *
              (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
              v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Zζ ∈ S_ro, (|c_j - κ| + |c_j| * (1 - (1 - ((K : ℝ) + 1) * p j) ^ n *
            (bgStepProb lam (p j) ∅) ^ (K + 1))) * M_lam ^ (K + 1) := by
          refine Finset.sum_le_sum fun Zζ hZζ => ?_
          rw [hS_ro_sum hpj Zζ hZζ]
          set g := (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zζ.1) *
            (bgStepProb lam (p j) ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card
          set term := (∏ t : Fin (K + 1), lam (Zζ.2 t)) *
            (1 - v) ^ (symmDiff (roundSupp Zζ.1 0) (roundSupp Zζ.1 (Fin.last K))).card *
            v ^ (roundSupp Zζ.1 0 ∩ roundSupp Zζ.1 (Fin.last K)).card
          have hfl := hlow_fac Zζ; have htb := hterm_bd Zζ
          have hrew : (q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P) *
              (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zζ.1) *
              (bgStepProb lam (p j) ∅) ^ (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t = ∅).card * term -
              κ * term = ((c_j - κ) + c_j * (g - 1)) * term := by dsimp only [c_j, g]; ring
          rw [hrew, abs_mul, abs_of_nonneg htb.1]
          have hab : |(c_j - κ) + c_j * (g - 1)| ≤ |c_j - κ| + |c_j| *
              (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1)) := by
            have h1 := abs_add_le (c_j - κ) (c_j * (g - 1))
            have hg_lo : (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1) ≤ g := hfl.1
            have hg_hi : g ≤ 1 := hfl.2
            have habs_g : |g - 1| = -(g - 1) := abs_of_nonpos (by linarith only [hg_hi])
            rw [abs_mul, habs_g] at h1
            have h2 := mul_le_mul_of_nonneg_left (by linarith only [hg_lo] :
              1 - g ≤ 1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1)) (abs_nonneg c_j)
            linarith only [h1, h2]
          exact mul_le_mul hab htb.2 htb.1 (le_trans (abs_nonneg _) hab)
      _ = (|c_j - κ| + |c_j| * (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1))) *
            ((S_ro.card : ℝ) * M_lam ^ (K + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < ε / 3 := by
          have hKp_nn : 0 ≤ ((K : ℝ) + 1) * p j := by positivity
          have h1 : 0 ≤ |c_j - κ| + |c_j| * (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1)) := by
            have ha := pow_le_one₀ ha0 (by linarith only [hKp_nn]) (n := n)
            have hb := pow_le_one₀ hbg0_nn hbg0_le1 (n := K + 1)
            have hab := le_trans (mul_le_of_le_one_right (pow_nonneg ha0 _) hb) ha
            have : 0 ≤ |c_j| * (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (bgStepProb lam (p j) ∅) ^ (K + 1)) :=
              mul_nonneg (abs_nonneg _) (by linarith only [hab])
            linarith only [abs_nonneg (c_j - κ), this]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right zero_le_one) h1) hro_e
  have hRem_err :
      |(∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1)| < ε / 3 := by
    have hnn : 0 ≤ (∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) :=
      div_nonneg (Finset.sum_nonneg fun Zζ _ =>
        mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK hv.1 hv.2 Zζ.1)
          (Finset.prod_nonneg fun _ _ => bgStepProb_nonneg hlam_nn (le_of_lt hpj) hsum1 _))
          (noisyReadoutProb_nonneg hqj0 hqj1 _ _)) (le_of_lt hpm1_pos)
    rw [abs_of_nonneg hnn]
    exact lt_of_le_of_lt (hS_rem_le hpj hpj1 hpjK hv.1 hv.2 hqj0 hqj1 hsum1) hre
  -- Combine all three `< ε / 3` bounds
  rw [hsplit_T]
  have htarget_eq :
      (if ℓ = C.zeroClass then P0_corr C P lam v
       else if ℓ = C.barLClass then PL_corr C P lam v + κ * Q_ro_corr C P K lam v else 0) =
      (if ℓ = C.zeroClass then P0_corr C P lam v
       else if ℓ = C.barLClass then PL_corr C P lam v else 0) +
      κ * (if ℓ = C.barLClass then Q_ro_corr C P K lam v else 0) := by
    by_cases h0 : ℓ = C.zeroClass
    · subst h0; simp [C.barLClass_ne_zeroClass.symm]
    · by_cases hb : ℓ = C.barLClass
      · subst hb; simp [C.barLClass_ne_zeroClass]
      · simp [h0, hb]
  rw [htarget_eq]
  set x1 := (∑ Zζ ∈ S_id, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
    noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) -
    (if ℓ = C.zeroClass then P0_corr C P lam v
     else if ℓ = C.barLClass then PL_corr C P lam v else 0)
  set x2 := (∑ Zζ ∈ S_ro, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
    noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) -
    κ * (if ℓ = C.barLClass then Q_ro_corr C P K lam v else 0)
  set x3 := (∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
    noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1)
  have hrew : (∑ Zζ ∈ S_id, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
      noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) +
    (∑ Zζ ∈ S_ro, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
      noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) +
    (∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
      noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar) / p j ^ (C.halfDist + 1) -
    ((if ℓ = C.zeroClass then P0_corr C P lam v
      else if ℓ = C.barLClass then PL_corr C P lam v else 0) +
     κ * (if ℓ = C.barLClass then Q_ro_corr C P K lam v else 0)) = x1 + x2 + x3 := by
    dsimp only [x1, x2, x3]; ring
  rw [hrew]
  linarith only [abs_add_le (x1 + x2) x3, abs_add_le x1 x2, hId_err, hRo_err, hRem_err]

set_option maxHeartbeats 800000 in
/-- **Theorem S8 — Full combined relative minimax lower bound under simultaneous spatially
correlated background faults `p_s = λ_s p^{|s|}` and noisy intermediate readout `q^{K μ_min}/p → κ`**:
whenever `0 < P_0(0; λ) - κ Q_ro(0; λ)` (subcritical scaling) AND
`0 < P_{ℓ(Lbar)}(v_B; λ) + κ Q_ro(v_B; λ) - P_0(v_B; λ)` (sign reversal at `v_B ∈ (0, 1)`),
the relative minimax excess risk stays strictly bounded away from zero as `(p_j, q_j) → (0⁺, 0⁺)`. -/
theorem theorem_S8_combined_relative_minimax {K : ℕ} (hK : 2 ≤ K)
    {lam : Finset (Fin n) → ℝ} (hlam0 : lam ∅ = 1) (hlam_nn : ∀ s, 0 ≤ lam s)
    {p q : ℕ → ℝ} {κ vB : ℝ} (hκ0 : 0 ≤ κ)
    (hvB0 : 0 < vB) (hvB1 : vB < 1)
    (ha_pos : 0 < P0_corr C P lam 0 - κ * Q_ro_corr C P K lam 0)
    (hb_pos : 0 < PL_corr C P lam vB + κ * Q_ro_corr C P K lam vB - P0_corr C P lam vB)
    (hp_pos : ∀ᶠ j in atTop, 0 < p j) (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j) (hq_zero : Tendsto q atTop (𝓝 0))
    (hkap : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ)) :
    let a : ℝ := P0_corr C P lam 0 - κ * Q_ro_corr C P K lam 0
    let b : ℝ := PL_corr C P lam vB + κ * Q_ro_corr C P K lam vB - P0_corr C P lam vB
    let M_lam : ℝ := max 1 (∑ s : Finset (Fin n), lam s)
    let B_corr : ℝ := (Nat.choose n (C.halfDist + 1) : ℝ) * (2 : ℝ) ^ (C.halfDist + 1) *
      ((K : ℝ) + 1) ^ (C.halfDist + 1) * (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) *
      M_lam ^ (K + 1)
    0 < B_corr ∧ 0 < a * b / ((a + b) * B_corr) ∧
    ∀ ε > 0, ∀ᶠ j in atTop,
      0 < bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))) ∧
      0 < bayesRisk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j))) ∧
      ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
        a * b / ((a + b) * B_corr) - ε ≤
          max ((risk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))) δ -
                bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j)))) /
                bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))))
              ((risk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j))) δ -
                bayesRisk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)))) /
                bayesRisk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)))) := by
  classical
  dsimp only
  set a : ℝ := P0_corr C P lam 0 - κ * Q_ro_corr C P K lam 0
  set b : ℝ := PL_corr C P lam vB + κ * Q_ro_corr C P K lam vB - P0_corr C P lam vB
  set M_lam : ℝ := max 1 (∑ s : Finset (Fin n), lam s)
  set B_corr : ℝ := (Nat.choose n (C.halfDist + 1) : ℝ) * (2 : ℝ) ^ (C.halfDist + 1) *
    ((K : ℝ) + 1) ^ (C.halfDist + 1) * (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) *
    M_lam ^ (K + 1)
  have hB_pos : 0 < B_corr := by
    have hn : C.halfDist + 1 ≤ n := by
      have hL : C.minLogical.card ≤ n := by simpa using Finset.card_le_univ C.minLogical
      rw [C.minLogical_card] at hL; omega
    have hch : (0 : ℝ) < (Nat.choose n (C.halfDist + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hcard : (0 : ℝ) < (Fintype.card (Fin (K + 1) → Finset (Fin n)) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => ∅⟩
    have hM : 0 < M_lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [B_corr]; positivity
  have hrel_pos : 0 < a * b / ((a + b) * B_corr) := by positivity
  refine ⟨hB_pos, hrel_pos, ?_⟩
  intro ε hε
  have hcont : ContinuousAt (fun x : ℝ × ℝ => x.1 * x.2 / ((x.1 + x.2) * B_corr)) (a, b) := by
    refine ContinuousAt.div (continuousAt_fst.mul continuousAt_snd)
      ((continuousAt_fst.add continuousAt_snd).mul continuousAt_const) ?_
    exact ne_of_gt (mul_pos (add_pos ha_pos hb_pos) hB_pos)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hcont ε hε
  let η : ℝ := min (δ0 / 4) (min (a / 4) (b / 4))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hall_ev : ∀ᶠ j in atTop, ∀ ℓ : C.LogicalClass, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |combinedJointMass C P K (p j) v (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) ℓ /
          p j ^ (C.halfDist + 1) -
        (if ℓ = C.zeroClass then P0_corr C P lam v
         else if ℓ = C.barLClass then PL_corr C P lam v + κ * Q_ro_corr C P K lam v else 0)| < η / 2 := by
    rw [Filter.eventually_all]
    intro ℓ
    exact combined_witness_leading_limit C P hK hlam0 hlam_nn hκ0 hp_pos hp_zero hq_nn hq_zero hkap ℓ
      (η / 2) (by positivity)
  have hcontA : ∀ᶠ j in atTop,
      |P0_corr C P lam (p j) - P0_corr C P lam 0| < η / 4 ∧
      |(PL_corr C P lam (p j) + κ * Q_ro_corr C P K lam (p j)) -
        (0 + κ * Q_ro_corr C P K lam 0)| < η / 4 := by
    have hP0_c : Continuous (P0_corr C P lam) := by
      unfold P0_corr
      exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_finsetSum _ fun _ _ => by fun_prop
    have hPL_c : Continuous (fun v => PL_corr C P lam v + κ * Q_ro_corr C P K lam v) := by
      unfold PL_corr Q_ro_corr
      exact (continuous_id.mul (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_finsetSum _ fun _ _ => by fun_prop)).add
        (continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => by fun_prop))
    have h1 : Tendsto (fun j => |P0_corr C P lam (p j) - P0_corr C P lam 0|) atTop (𝓝 0) := by
      simpa using (((hP0_c.tendsto 0).comp hp_zero).sub (tendsto_const_nhds (x := P0_corr C P lam 0))).abs
    have hPL0 : PL_corr C P lam 0 = 0 := by simp [PL_corr]
    have h2 : Tendsto (fun j => |(PL_corr C P lam (p j) + κ * Q_ro_corr C P K lam (p j)) -
        (0 + κ * Q_ro_corr C P K lam 0)|) atTop (𝓝 0) := by
      simpa [hPL0] using (((hPL_c.tendsto 0).comp hp_zero).sub
        (tendsto_const_nhds (x := PL_corr C P lam 0 + κ * Q_ro_corr C P K lam 0))).abs
    exact ((tendsto_order.mp h1).2 (η / 4) (by positivity)).and
      ((tendsto_order.mp h2).2 (η / 4) (by positivity))
  have hsm : ∀ᶠ j in atTop, p j < 1 ∧ ((K : ℝ) + 1) * p j ≤ 1 ∧ q j < 1 ∧
      ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p j ^ s'.card < 1 := by
    have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
    have h2 : ∀ᶠ j in atTop, q j < 1 := (tendsto_order.mp hq_zero).2 1 (by norm_num)
    have h3 : ∀ᶠ j in atTop,
        ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, lam s' * p j ^ s'.card < 1 := by
      have ht : Tendsto (fun j => ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          lam s' * p j ^ s'.card) atTop (𝓝 0) := by
        have h0 : ∑ s' ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (0 : ℝ) = 0 := by simp
        rw [← h0]
        refine tendsto_finsetSum _ fun s' hs' => ?_
        have hpos : 0 < s'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs').1)
        have hpow0 : Tendsto (fun j => p j ^ s'.card) atTop (𝓝 0) := by
          simpa [zero_pow (by omega : s'.card ≠ 0)] using hp_zero.pow s'.card
        simpa using (tendsto_const_nhds (x := lam s')).mul hpow0
      exact (tendsto_order.mp ht).2 1 (by norm_num)
    filter_upwards [hp_pos, h1, h2, h3] with j hpj hj1 hj2 hj3
    have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
    have h1' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj1
    exact ⟨by nlinarith only [hpj, h1', hK1], by linarith only [h1'], hj2, hj3⟩
  filter_upwards [hp_pos, hq_nn, hsm, hall_ev, hcontA]
    with j hpj hqj0 ⟨hpj1, hpjK, hqj1, hsum1⟩ hlim ⟨hA0, hAL⟩
  have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
  have hbg0_pos : 0 < bgStepProb lam (p j) ∅ := by unfold bgStepProb; rw [if_pos rfl]; linarith only [hsum1]
  -- Positivity of Bayes risk on BOTH laws: the `ζ = 0` slice of `combinedJointMass` equals
  -- `(bgStepProb lam (p j) ∅)^{K+1} * noisyJointMass`, which already has strictly positive mass in
  -- BOTH `zeroClass` and `barLClass` on `noisyWitnessRecord`!
  have hpos_both : ∀ v : ℝ, 0 < v → v < 1 →
      0 < bayesRisk (combinedJointMass C P K (p j) v (q j) (bgStepProb lam (p j))) := by
    intro v hv0 hv1
    have hbg_nn := bgStepProb_nonneg hlam_nn (le_of_lt hpj) (le_of_lt hsum1)
    have hslice : ∀ ℓ : C.LogicalClass,
        (bgStepProb lam (p j) ∅) ^ (K + 1) * noisyJointMass C P K (p j) v (q j) (noisyWitnessRecord C P K) ℓ ≤
        combinedJointMass C P K (p j) v (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) ℓ := by
      intro ℓ
      unfold noisyJointMass combinedJointMass
      rw [Finset.mul_sum]
      let ι : (Fin n → Fin (K + 1) → Bool) → (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) :=
        fun Z => (Z, fun _ => ∅)
      have htot0 : ∀ Z : Fin n → Fin (K + 1) → Bool, totalTraj Z (fun _ => ∅) = Z := fun Z => by
        funext i t; simp [totalTraj]
      have hbg0 : bgSeqProb (bgStepProb lam (p j)) (fun _ : Fin (K + 1) => (∅ : Finset (Fin n))) =
          (bgStepProb lam (p j) ∅) ^ (K + 1) := by unfold bgSeqProb; simp
      have hrew : (∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            C.syndrome (terminalErr Z) = noisyWitnessRecord C P K (Fin.last K) ∧
            cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) Z = some ℓ),
          (bgStepProb lam (p j) ∅) ^ (K + 1) *
            (multiWordProb (p j) (cssDeadTimeRet K v) Z *
              noisyReadoutProb (q j) (cumSyndromeRecord C Z) (noisyWitnessRecord C P K))) =
          ∑ Zζ ∈ (Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            C.syndrome (terminalErr Z) = noisyWitnessRecord C P K (Fin.last K) ∧
            cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) Z = some ℓ)).image ι,
          multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (bgStepProb lam (p j)) Zζ.2 *
            noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) (noisyWitnessRecord C P K) := by
        rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
        refine Finset.sum_congr rfl fun Z _ => ?_
        dsimp only [ι]; rw [hbg0, htot0 Z]; ring
      rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun Zζ _ _ =>
        mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK (le_of_lt hv0) (le_of_lt hv1) Zζ.1)
          (Finset.prod_nonneg fun _ _ => hbg_nn _)) (noisyReadoutProb_nonneg hqj0 (le_of_lt hqj1) _ _)
      intro Zζ hZζ
      rcases Finset.mem_image.mp hZζ with ⟨Z, hZ, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ι, htot0 Z] at hZ ⊢
      exact hZ
    have hnoisy_pos_of_mult : ∀ ℓ : C.LogicalClass, 0 < cssMult C P ℓ →
        0 < noisyJointMass C P K (p j) v (q j) (noisyWitnessRecord C P K) ℓ := by
      intro ℓ hmult
      obtain ⟨hlead_card, hlead_adm⟩ := leadTraj_equiv_pairs C P hK ℓ
      have hlead_pos : 0 < (Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
          cssSyndromeRecord C Z = witnessRecord P K ∧
          cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ ∧
          trajWeight Z = C.halfDist + 1).card := by rw [hlead_card]; exact hmult
      obtain ⟨Z1, hZ1_lead⟩ := Finset.card_pos.mp hlead_pos
      have hZ1_adm : isCSSDeadTimeTraj Z1 := hlead_adm Z1 hZ1_lead
      have hZ1_rec : cssSyndromeRecord C Z1 = witnessRecord P K := (Finset.mem_filter.mp hZ1_lead).2.1
      have hZ1_cls : cssTrajClass C (P.S₁ ∪ P.S₂) Z1 = some ℓ := (Finset.mem_filter.mp hZ1_lead).2.2.1
      have hcum := (cumSyndromeRecord_eq_noisyWitness_iff C P hK Z1).mpr hZ1_rec
      have hZ1_mem : Z1 ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
          C.syndrome (terminalErr Z) = noisyWitnessRecord C P K (Fin.last K) ∧
          cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) Z = some ℓ) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlast := congrFun hcum (Fin.last K); rw [cumSyndromeRecord_last] at hlast
        exact ⟨hlast, by simpa [noisyRefCorr_witness] using hZ1_cls⟩
      obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK (p j) v hZ1_adm
      have h1mv_pos : 0 < 1 - v := sub_pos.mpr hv1
      have hbase_pos : 0 < 1 - ((K : ℝ) + 1) * p j + p j * v := by nlinarith only [hpj, hpjK, hv0]
      have hmp_pos : 0 < multiWordProb (p j) (cssDeadTimeRet K v) Z1 := by rw [hex]; positivity
      have hro_pos : 0 < noisyReadoutProb (q j) (cumSyndromeRecord C Z1) (noisyWitnessRecord C P K) := by
        have hfl : interFlipCount (cumSyndromeRecord C Z1) (noisyWitnessRecord C P K) = 0 :=
          (interFlipCount_eq_zero_iff _ _).mpr fun t => by rw [hcum]
        unfold noisyReadoutProb
        rw [if_pos (by rw [hcum]), hfl, pow_zero, one_mul]
        exact pow_pos (sub_pos.mpr hqj1) _
      unfold noisyJointMass
      exact lt_of_lt_of_le (mul_pos hmp_pos hro_pos) (Finset.single_le_sum (fun Z _ =>
        mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK (le_of_lt hv0) (le_of_lt hv1) Z)
          (noisyReadoutProb_nonneg hqj0 (le_of_lt hqj1) _ _)) hZ1_mem)
    have h0_pos := hnoisy_pos_of_mult C.zeroClass (cssMult_zero_pos C P)
    have hL_pos := hnoisy_pos_of_mult C.barLClass (cssMult_barL_pos C P)
    exact bayesRisk_pos_of_two_pos_classes
      (combinedJointMass_nonneg C P hK (le_of_lt hpj) hpjK (le_of_lt hv0) (le_of_lt hv1)
        hqj0 (le_of_lt hqj1) hbg_nn)
      C.barLClass_ne_zeroClass.symm
      (lt_of_lt_of_le (mul_pos (pow_pos hbg0_pos _) h0_pos) (hslice C.zeroClass))
      (lt_of_lt_of_le (mul_pos (pow_pos hbg0_pos _) hL_pos) (hslice C.barLClass))
  have hRA_pos := hpos_both (p j) hpj hpj1
  have hRB_pos := hpos_both vB hvB0 hvB1
  have hη_le_a4 : η ≤ a / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_b4 : η ≤ b / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hη_le_d4 : η ≤ δ0 / 4 := min_le_left _ _
  let a' : ℝ := a - 2 * η
  let b' : ℝ := b - 2 * η
  have ha'_pos : 0 < a' := by dsimp only [a']; linarith only [ha_pos, hη_le_a4]
  have hb'_pos : 0 < b' := by dsimp only [b']; linarith only [hb_pos, hη_le_b4]
  have hQ0_nn : 0 ≤ κ * Q_ro_corr C P K lam 0 := by
    refine mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => hlam_nn _) (pow_nonneg (by norm_num) _))
  have hA_gap : ∀ ℓ : C.LogicalClass, ℓ ≠ C.zeroClass →
      a' * p j ^ (C.halfDist + 1) ≤
        maxClassMass (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))) (noisyWitnessRecord C P K) -
        combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) ℓ := by
    intro ℓ hℓ0
    have h0 := hlim C.zeroClass (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    simp only [↓reduceIte] at h0
    have hℓ := hlim ℓ (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    have hle_max := le_maxClassMass
      (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))) (noisyWitnessRecord C P K) C.zeroClass
    have hsub_ge : a' ≤
        combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) C.zeroClass /
          p j ^ (C.halfDist + 1) -
        combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) ℓ /
          p j ^ (C.halfDist + 1) := by
      by_cases hℓb : ℓ = C.barLClass
      · simp only [if_neg hℓ0, if_pos hℓb] at hℓ
        have h01 := (abs_lt.mp h0).1; have hℓ2 := (abs_lt.mp hℓ).2
        have hA1 := (abs_lt.mp hA0).1; have hAL2 := (abs_lt.mp hAL).2
        dsimp only [a', a]; linarith only [h01, hℓ2, hA1, hAL2, hη_pos]
      · simp only [if_neg hℓ0, if_neg hℓb] at hℓ
        have h01 := (abs_lt.mp h0).1; have hℓ2 := (abs_lt.mp hℓ).2
        have hA1 := (abs_lt.mp hA0).1
        dsimp only [a', a]; linarith only [h01, hℓ2, hA1, hQ0_nn, hη_pos]
    rw [← sub_div, le_div_iff₀ hpm1_pos] at hsub_ge
    linarith only [hle_max, hsub_ge]
  have hB_gap :
      b' * p j ^ (C.halfDist + 1) ≤
        maxClassMass (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j))) (noisyWitnessRecord C P K) -
        combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) C.zeroClass := by
    have h0 := hlim C.zeroClass vB ⟨le_of_lt hvB0, le_of_lt hvB1⟩
    simp only [↓reduceIte] at h0
    have hL := hlim C.barLClass vB ⟨le_of_lt hvB0, le_of_lt hvB1⟩
    simp only [if_neg C.barLClass_ne_zeroClass, ↓reduceIte] at hL
    have hle_max := le_maxClassMass
      (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j))) (noisyWitnessRecord C P K) C.barLClass
    have hsub_ge : b' ≤
        combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) C.barLClass /
          p j ^ (C.halfDist + 1) -
        combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)) (noisyWitnessRecord C P K) C.zeroClass /
          p j ^ (C.halfDist + 1) := by
      have h02 := (abs_lt.mp h0).2; have hL1 := (abs_lt.mp hL).1
      dsimp only [b', b]; linarith only [h02, hL1, hη_pos]
    rw [← sub_div, le_div_iff₀ hpm1_pos] at hsub_ge
    linarith only [hle_max, hsub_ge]
  have hRA_ub := combined_bayesRisk_le_union C P hK hlam_nn (le_of_lt hpj) (le_of_lt hpj1) hpjK
    (le_of_lt hpj) (le_of_lt hpj1) hqj0 (le_of_lt hqj1) (le_of_lt hsum1)
  have hRB_ub := combined_bayesRisk_le_union C P hK hlam_nn (le_of_lt hpj) (le_of_lt hpj1) hpjK
    (le_of_lt hvB0) (le_of_lt hvB1) hqj0 (le_of_lt hqj1) (le_of_lt hsum1)
  refine ⟨hRA_pos, hRB_pos, ?_⟩
  intro δ
  have habs := minimax_single_record_two_law
    (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j)))
    (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)))
    (noisyWitnessRecord C P K) C.zeroClass
    (mul_pos ha'_pos hpm1_pos) (mul_pos hb'_pos hpm1_pos) hA_gap hB_gap δ
  have hden_pos : 0 < B_corr * p j ^ (C.halfDist + 1) := mul_pos hB_pos hpm1_pos
  have hrat_eq : a' * b' / ((a' + b') * B_corr) =
      ((a' * p j ^ (C.halfDist + 1)) * (b' * p j ^ (C.halfDist + 1)) /
        (a' * p j ^ (C.halfDist + 1) + b' * p j ^ (C.halfDist + 1))) /
      (B_corr * p j ^ (C.halfDist + 1)) := by
    field_simp [ne_of_gt hpm1_pos, ne_of_gt hB_pos, ne_of_gt (add_pos ha'_pos hb'_pos)]
  have hmax_div :
      max (risk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))))
          (risk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)))) /
        (B_corr * p j ^ (C.halfDist + 1)) ≤
      max ((risk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j)))) /
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (bgStepProb lam (p j))))
          ((risk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)))) /
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (bgStepProb lam (p j)))) := by
    rw [div_le_iff₀ hden_pos, max_le_iff]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hden_pos))
      rw [div_mul_eq_mul_div, le_div_iff₀ hRA_pos]
      exact mul_le_mul_of_nonneg_left hRA_ub (sub_nonneg.mpr (bayesRisk_le_risk _ δ))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hden_pos))
      rw [div_mul_eq_mul_div, le_div_iff₀ hRB_pos]
      exact mul_le_mul_of_nonneg_left hRB_ub (sub_nonneg.mpr (bayesRisk_le_risk _ δ))
  have hdiv_ge := le_trans (hrat_eq ▸ div_le_div_of_nonneg_right habs (le_of_lt hden_pos)) hmax_div
  have hdist : dist (a', b') (a, b) < δ0 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |a' - a| = 2 * η := by
      dsimp only [a']; rw [show a - 2 * η - a = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    have h2 : |b' - b| = 2 * η := by
      dsimp only [b']; rw [show b - 2 * η - b = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h1, h2, max_self]; linarith only [hη_le_d4, hδ0_pos]
  have hclose := Real.dist_eq _ _ ▸ hδ0 hdist
  linarith only [(abs_lt.mp hclose).1, hdiv_ge]

end SpatiallyCorrelatedSection

/-! ### 6. Concrete `Rep [[5,1,5]]` code & exact quadratic pair invariance (Theorem S8(iii)) -/

section Rep5QuadraticExact

/-- Concrete `k = 1`, `d_X = 5` (`m = 2`) CSS code: the 5-qubit bit-flip repetition code
(`n = 5, r = 4`, adjacent checks `{0,1}`, `{1,2}`, `{2,3}`, `{3,4}`, `S_X = {∅}`, `Lbar = univ`). -/
def rep5CSSCode : CSSCode 5 4 where
  checkZ j :=
    match j.val with
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2, 3}
    | _ => {3, 4}
  stabX := {∅}
  empty_mem_stabX := by simp
  symmDiff_mem_stabX := by intro s₁ s₂ h₁ h₂; simp_all
  stabX_subset_ker := by intro s hs j; simp only [Finset.mem_singleton] at hs; subst hs; simp
  no_weight_one_stab := by intro s hs hc; simp only [Finset.mem_singleton] at hs; subst hs; simp at hc
  halfDist := 2
  halfDist_pos := by omega
  dist_le := by
    intro c hc hnot
    have hne : c ≠ ∅ := fun h => hnot (by simp [h])
    have pair_iff : ∀ (a b : Fin 5) (j : Fin 4), a ≠ b →
        (match j.val with | 0 => ({0, 1} : Finset (Fin 5)) | 1 => {1, 2} | 2 => {2, 3} | _ => {3, 4}) = {a, b} →
        (a ∈ c ↔ b ∈ c) := by
      intro a b j hab hj
      have hcj := hc j; rw [hj] at hcj
      by_cases ha : a ∈ c <;> by_cases hb : b ∈ c
      · exact ⟨fun _ => hb, fun _ => ha⟩
      · exfalso
        have hinter : c ∩ {a, b} = {a} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; rfl; exact absurd hx hb
          · rintro rfl; exact ⟨ha, Or.inl rfl⟩
        rw [hinter] at hcj; simp at hcj
      · exfalso
        have hinter : c ∩ {a, b} = {b} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; exact absurd hx ha; rfl
          · rintro rfl; exact ⟨hb, Or.inr rfl⟩
        rw [hinter] at hcj; simp at hcj
      · exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    have h01 : (0 : Fin 5) ∈ c ↔ (1 : Fin 5) ∈ c := pair_iff 0 1 0 (by decide) rfl
    have h12 : (1 : Fin 5) ∈ c ↔ (2 : Fin 5) ∈ c := pair_iff 1 2 1 (by decide) rfl
    have h23 : (2 : Fin 5) ∈ c ↔ (3 : Fin 5) ∈ c := pair_iff 2 3 2 (by decide) rfl
    have h34 : (3 : Fin 5) ∈ c ↔ (4 : Fin 5) ∈ c := pair_iff 3 4 3 (by decide) rfl
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
    have h2 : (2 : Fin 5) ∈ c := by
      fin_cases x
      · exact h12.mp (h01.mp hx)
      · exact h12.mp hx
      · exact hx
      · exact h23.mpr hx
      · exact h23.mpr (h34.mpr hx)
    have huniv : c = Finset.univ := by
      ext i; fin_cases i
      · simp [h01.mpr (h12.mpr h2)]
      · simp [h12.mpr h2]
      · simp [h2]
      · simp [h23.mp h2]
      · simp [h34.mp (h23.mp h2)]
    rw [huniv]; decide
  minLogical := Finset.univ
  minLogical_inKer := by intro j; fin_cases j <;> decide
  minLogical_not_mem_stabX := by decide
  minLogical_card := by decide

/-- Canonical witness partition `S₁ = {0, 1}`, `S₂ = {2}`, `R = {3, 4}` for `Rep [[5,1,5]]`. -/
def rep5WitnessPartition : rep5CSSCode.WitnessPartition where
  S₁ := {0, 1}
  S₂ := {2}
  R := {3, 4}
  card_S₁ := by decide
  card_S₂ := by decide
  card_R := by decide
  disj_12 := by decide
  disj_1R := by decide
  disj_2R := by decide
  union_eq := by decide

/-- Symmetric quadratic adjacent-pair amplitude function on `Rep [[5,1,5]]`: `λ_∅ = 1`,
`λ_{{0,1}} = λ_{{1,2}} = λ_{{2,3}} = λ_{{3,4}} = c₂`, and `0` elsewhere. -/
def rep5AdjLam (c₂ : ℝ) (s : Finset (Fin 5)) : ℝ :=
  if s = ∅ then 1
  else if s = {0, 1} ∨ s = {1, 2} ∨ s = {2, 3} ∨ s = {3, 4} then c₂
  else 0

/-- A.3 and A.6 use the same two singleton families of leading pairs. -/
theorem rep5_leading_pairs :
    leadBoundaryPairs rep5CSSCode rep5WitnessPartition rep5CSSCode.zeroClass = {({0, 1}, {2})} ∧
    leadBoundaryPairs rep5CSSCode rep5WitnessPartition rep5CSSCode.barLClass = {({2, 3, 4}, {2})} := by
  -- Helper: on `rep5CSSCode`, `inKer s ↔ s = ∅ ∨ s = Finset.univ`
  have hker_iff : ∀ s : Finset (Fin 5), rep5CSSCode.inKer s ↔ s = ∅ ∨ s = Finset.univ := by
    intro s
    constructor
    · intro hker
      by_cases h0 : s = ∅
      · exact Or.inl h0
      · right
        have hnot : s ∉ rep5CSSCode.stabX := by simp [rep5CSSCode, h0]
        have hge : 5 ≤ s.card := rep5CSSCode.dist_le s hker hnot
        exact Finset.eq_univ_of_card s (le_antisymm (by simpa using Finset.card_le_univ s) hge)
    · rintro (rfl | rfl)
      · exact rep5CSSCode.inKer_empty
      · exact rep5CSSCode.minLogical_inKer
  have hsyn_S1 : ∀ A : Finset (Fin 5), rep5CSSCode.syndrome A = rep5CSSCode.syndrome {0, 1} ↔
      A = {0, 1} ∨ A = {2, 3, 4} := by
    intro A
    rw [rep5CSSCode.syndrome_eq_iff_symmDiff_inKer, hker_iff]
    constructor
    · rintro (h | h)
      · left; exact symmDiff_eq_bot.mp h
      · right; ext x; have := Finset.mem_symmDiff.mp (h ▸ Finset.mem_univ x); fin_cases x <;> simp_all
    · rintro (rfl | rfl)
      · left; exact symmDiff_self_empty _
      · right; decide
  have hsyn_S2 : ∀ B : Finset (Fin 5), rep5CSSCode.syndrome B = rep5CSSCode.syndrome {2} ↔
      B = {2} ∨ B = {0, 1, 3, 4} := by
    intro B
    rw [rep5CSSCode.syndrome_eq_iff_symmDiff_inKer, hker_iff]
    constructor
    · rintro (h | h)
      · left; exact symmDiff_eq_bot.mp h
      · right; ext x; have := Finset.mem_symmDiff.mp (h ▸ Finset.mem_univ x); fin_cases x <;> simp_all
    · rintro (rfl | rfl)
      · left; exact symmDiff_self_empty _
      · right; decide
  have hlead0 : leadBoundaryPairs rep5CSSCode rep5WitnessPartition rep5CSSCode.zeroClass =
      {({0, 1}, {2})} := by
    ext ⟨A, B⟩
    simp only [leadBoundaryPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, rep5WitnessPartition]
    constructor
    · rintro ⟨hA, hB, hU, hker, hcls⟩
      have hA' := (hsyn_S1 A).mp hA
      have hB' := (hsyn_S2 B).mp hB
      rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exfalso; revert hU; decide
      · exfalso
        have hst := (rep5CSSCode.classOf_eq_zeroClass_iff hker).mp hcls
        revert hst; decide
      · exfalso; revert hU; decide
    · rintro ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, by decide, ⟨?_, ?_⟩⟩
      · have hsd : symmDiff (symmDiff ({0, 1} : Finset (Fin 5)) {2}) ({0, 1} ∪ {2}) = ∅ := by decide
        rw [hsd]; exact rep5CSSCode.inKer_empty
      · have hsd : symmDiff (symmDiff ({0, 1} : Finset (Fin 5)) {2}) ({0, 1} ∪ {2}) = ∅ := by decide
        rw [rep5CSSCode.classOf_eq_zeroClass_iff, hsd]; exact rep5CSSCode.empty_mem_stabX
  have hleadL : leadBoundaryPairs rep5CSSCode rep5WitnessPartition rep5CSSCode.barLClass =
      {({2, 3, 4}, {2})} := by
    ext ⟨A, B⟩
    simp only [leadBoundaryPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, rep5WitnessPartition]
    constructor
    · rintro ⟨hA, hB, hU, hker, hcls⟩
      have hA' := (hsyn_S1 A).mp hA
      have hB' := (hsyn_S2 B).mp hB
      rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
      · exfalso
        have hst : symmDiff (symmDiff ({0, 1} : Finset (Fin 5)) {2}) ({0, 1} ∪ {2}) = ∅ := by decide
        have hz : rep5CSSCode.classOf _ hker = rep5CSSCode.zeroClass :=
          (rep5CSSCode.classOf_eq_zeroClass_iff hker).mpr (by rw [hst]; exact rep5CSSCode.empty_mem_stabX)
        exact rep5CSSCode.barLClass_ne_zeroClass (hcls.symm.trans hz)
      · exfalso; revert hU; decide
      · exact ⟨rfl, rfl⟩
      · exfalso; revert hU; decide
    · rintro ⟨rfl, rfl⟩
      refine ⟨(hsyn_S1 {2, 3, 4}).mpr (Or.inr rfl), rfl, by decide, ⟨?_, ?_⟩⟩
      · have hsd : symmDiff (symmDiff ({2, 3, 4} : Finset (Fin 5)) {2}) ({0, 1} ∪ {2}) = Finset.univ := by decide
        rw [hsd]; exact rep5CSSCode.minLogical_inKer
      · have hsd : symmDiff (symmDiff ({2, 3, 4} : Finset (Fin 5)) {2}) ({0, 1} ∪ {2}) = Finset.univ := by decide
        rw [CSSCode.barLClass, rep5CSSCode.classOf_eq_iff, hsd]
        change symmDiff (Finset.univ : Finset (Fin 5)) Finset.univ ∈ ({∅} : Finset (Finset (Fin 5)))
        decide
  exact ⟨hlead0,hleadL⟩

/-- **Theorem S8(iii) — Exact closed-form `Rep [[5,1,5]]` invariance under arbitrarily large
symmetric quadratic adjacent pair rates `c₂ ≥ 0`**:
`P_0(v; c₂) = (1 - v) ((1 - v)² + c₂)` and `P_{ℓ(Lbar)}(v; c₂) = v ((1 - v)² + c₂)`,
keeping the exact crossing point `v_* = 1 / 2` completely invariant for ALL `c₂ ≥ 0`! -/
theorem rep5_quadratic_exact_invariance (c₂ v : ℝ) :
    P0_corr rep5CSSCode rep5WitnessPartition (rep5AdjLam c₂) v = (1 - v) * ((1 - v) ^ 2 + c₂) ∧
    PL_corr rep5CSSCode rep5WitnessPartition (rep5AdjLam c₂) v = v * ((1 - v) ^ 2 + c₂) ∧
    (0 ≤ c₂ → 0 < v → v < 1 →
      (P0_corr rep5CSSCode rep5WitnessPartition (rep5AdjLam c₂) v <
        PL_corr rep5CSSCode rep5WitnessPartition (rep5AdjLam c₂) v ↔ 1 / 2 < v)) := by
  obtain ⟨hlead0,hleadL⟩ := rep5_leading_pairs
  have hP0 : P0_corr rep5CSSCode rep5WitnessPartition (rep5AdjLam c₂) v = (1 - v) * ((1 - v) ^ 2 + c₂) := by
    unfold P0_corr
    rw [hlead0, Finset.sum_singleton]
    have hp1 : ({0, 1} : Finset (Fin 5)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
    have hp2 : ({2} : Finset (Fin 5)).powerset = {∅, {2}} := by decide
    have hlam_e : rep5AdjLam c₂ ∅ = 1 := rfl
    have hlam_0 : rep5AdjLam c₂ {0} = 0 := by unfold rep5AdjLam; rw [if_neg (by decide), if_neg (by decide)]
    have hlam_1 : rep5AdjLam c₂ {1} = 0 := by unfold rep5AdjLam; rw [if_neg (by decide), if_neg (by decide)]
    have hlam_2 : rep5AdjLam c₂ {2} = 0 := by unfold rep5AdjLam; rw [if_neg (by decide), if_neg (by decide)]
    have hlam_01 : rep5AdjLam c₂ {0, 1} = c₂ := by unfold rep5AdjLam; rw [if_neg (by decide), if_pos (by decide)]
    have hc_e : (∅ : Finset (Fin 5)).card = 0 := rfl
    have hc_01 : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
    have hhd : rep5CSSCode.halfDist = 2 := rfl
    rw [hp1, hp2, hhd]
    simp_rw [Finset.sum_insert (by decide : (∅ : Finset (Fin 5)) ∉ ({{2}} : Finset (Finset (Fin 5)))),
      Finset.sum_singleton]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hlam_e, hlam_0, hlam_1, hlam_2, hlam_01, hc_e, hc_01]
    ring
  have hPL : PL_corr rep5CSSCode rep5WitnessPartition (rep5AdjLam c₂) v = v * ((1 - v) ^ 2 + c₂) := by
    unfold PL_corr
    rw [hleadL, Finset.sum_singleton]
    have hs1 : (({2, 3, 4} : Finset (Fin 5)) \ {2}).powerset = {∅, {3}, {4}, {3, 4}} := by decide
    have hs2 : (({2} : Finset (Fin 5)) \ {2, 3, 4}).powerset = {∅} := by decide
    have hlam_e : rep5AdjLam c₂ ∅ = 1 := rfl
    have hlam_3 : rep5AdjLam c₂ {3} = 0 := by unfold rep5AdjLam; rw [if_neg (by decide), if_neg (by decide)]
    have hlam_4 : rep5AdjLam c₂ {4} = 0 := by unfold rep5AdjLam; rw [if_neg (by decide), if_neg (by decide)]
    have hlam_34 : rep5AdjLam c₂ {3, 4} = c₂ := by unfold rep5AdjLam; rw [if_neg (by decide), if_pos (by decide)]
    have hc_e : (∅ : Finset (Fin 5)).card = 0 := rfl
    have hc_34 : ({3, 4} : Finset (Fin 5)).card = 2 := by decide
    have hhd : rep5CSSCode.halfDist = 2 := rfl
    rw [hs1, hs2, hhd]
    simp_rw [Finset.sum_singleton]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hlam_e, hlam_3, hlam_4, hlam_34, hc_e, hc_34]
    ring
  refine ⟨hP0, hPL, ?_⟩
  intro hc2 _ hv1
  rw [hP0, hPL]
  have hfac : 0 < (1 - v) ^ 2 + c₂ := by
    have : 0 < (1 - v) ^ 2 := sq_pos_of_pos (sub_pos.mpr hv1)
    linarith only [this, hc2]
  constructor
  · intro h; nlinarith only [h, hfac]
  · intro h; nlinarith only [h, hfac]

end Rep5QuadraticExact

end RenewalQEC
