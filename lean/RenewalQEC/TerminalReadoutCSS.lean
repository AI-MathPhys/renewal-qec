import RenewalQEC.NoisySyndromeCSS

/-!
# Robustness Under Destructive Terminal Data-Qubit Readout Errors (Theorem S3)

This file formalizes **Theorem S3** (`thm:supp_terminal_readout`, SI Section A.5; original Lean
identifier `theorem_S7_terminal_readout_relative_minimax`) from *Temporal fault memory and the
limits of local noise calibration in quantum error correction*, completing the full constructive
proof under simultaneous:
- phenomenological intermediate check-readout errors `η_{t,j} ~ Bernoulli(q)` (`1 ≤ t ≤ K`)
  satisfying `q^K = o(p)` (including every proportional ray `q = c p`), and
- destructive terminal data-qubit readout bit-flip errors `ξ_j ~ Bernoulli(q_data)` at the
  final round with proportional scaling `q_data = c_data · p` (`c_data > 0`), shifting both the
  measured terminal syndrome `σ̃_{K+1} = H_Z (E_{K+1} ⊕ ξ)` and the measured logical parity
  `L_obs = ℓ(E_{K+1} ⊕ ξ)`.

## Complete Proof Structure

For any admissible arbitrary-rate CSS code `C` (`d_X = 2m + 1 ≥ 3`, no weight-1 `X`-stabilizers),
any witness partition `P = (S₁, S₂, R)` of `Lbar` (`|S₁| = |R| = m`, `|S₂| = 1`, where `S₂ = {u_*}`),
and any calibration horizon `K ≥ 2`, consider the single-qubit-initialized witness record
`σ̃_term* = (H_Z e_{S₂}, …, H_Z e_{S₂}, H_Z e_R)`.

1. **Mandatory readout-error barrier (`term_muMin_barrier`)**: no subset `E ⊆ U` of any
   weight-`m` support `U ∈ U_m` can reproduce `s_0 = H_Z e_{S₂}`. Hence every history `(Z, ξ)`
   with `|U| + |ξ| = m` requires at least `K` intermediate readout flips (`O(p^m q^K) = o(p^{m+1})`).
2. **Interior-fault exclusion (`term_no_interior_at_lead`)**: every dead-time history `(Z, ξ)`
   with `|U| + |ξ| = m + 1` and zero intermediate readout flips has `z_2 = ⋯ = z_K = ∅`.
3. **Complete leading-order class separation (`term_lead_class_separation`)**: every remaining
   leading history `(Z, ξ)` (`|A ∪ B| + |ξ| = m + 1`, zero interior faults, zero readout flips)
   has either:
   - `|A ∩ B| = 0` and logical class `0` (contributing `(1 - v)^{|A|+|B|} c_data^{|ξ|} p^{m+1}`
     with `|A| + |B| ≥ 1`), or
   - `|A ∩ B| = 1` and logical class `ℓ(Lbar)` (contributing `v (1 - v)^{|A ∆ B|} c_data^{|ξ|} p^{m+1}`).
   All other logical classes `ℓ ∉ {0, ℓ(Lbar)}` have zero leading histories (`O(p^{m+2} + p^{m+1}q)`).
4. **Complete boundary signs & crossing (`term_boundary_signs`, `exists_term_crossing`)**:
   - At `v = 0`: `P_0^term(0; c_data) ≥ c_data^m > 0` (from `(A=S₂, B=∅, ξ=S₁)`) and `P_L^term(0) = 0`.
   - At `v = 1`: `P_0^term(1; c_data) = 0` and `P_L^term(1; c_data) ≥ c_data^m > 0` (from `(A=S₂, B=S₂, ξ=R)`).
   Hence `F^term(0) < 0 < F^term(1)`, guaranteeing a sign-change crossing in `(0, 1)` and strictly
   positive margin `F^term(v_B) > 0` for all `v_B` sufficiently close to `1` (and a unique crossing
   on `(0, 1)` when `d_X = 3`).
5. **Uniform terminal Bayes-risk upper bound (`term_bayesRisk_le_union`)**:
   `R_h* ≤ C(n, m + 1) (K + 1 + c_data)^{m+1} p^{m+1}` uniformly in `q ∈ [0, 1]`.
6. **Nonvanishing relative minimax excess risk (`theorem_S7_terminal_readout_relative_minimax`)**:
   for every fixed `c_data > 0`, every sequence `(p_j, q_j) → (0⁺, 0⁺)` with `q_j^K / p_j → 0`,
   and every `v_B ∈ (0, 1)` with `F^term(v_B; c_data) > 0`, the relative minimax excess risk stays
   bounded away from zero.
-/

open scoped BigOperators Topology
open Filter

namespace RenewalQEC

section TerminalReadoutSection

variable {n r : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

/-! ### 1. Destructive terminal data-qubit readout channel & joint mass table -/

/-- Probability of destructive terminal data-qubit readout error support `ξ ⊆ Fin n` under i.i.d.
bit-flip rate `q_data`. -/
def termReadoutProb {n : ℕ} (q_data : ℝ) (ξ : Finset (Fin n)) : ℝ :=
  q_data ^ ξ.card * (1 - q_data) ^ (n - ξ.card)

lemma termReadoutProb_nonneg {n : ℕ} {q_data : ℝ} (hq0 : 0 ≤ q_data) (hq1 : q_data ≤ 1)
    (ξ : Finset (Fin n)) : 0 ≤ termReadoutProb q_data ξ :=
  mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

lemma termReadoutProb_le_pow {n : ℕ} {q_data : ℝ} (hq0 : 0 ≤ q_data) (hq1 : q_data ≤ 1)
    (ξ : Finset (Fin n)) : termReadoutProb q_data ξ ≤ q_data ^ ξ.card :=
  mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith))

lemma sum_termReadoutProb_eq_one {n : ℕ} (q_data : ℝ) :
    ∑ ξ : Finset (Fin n), termReadoutProb q_data ξ = 1 := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun f => Finset.univ.filter fun i => f i = true
      invFun := fun ξ i => decide (i ∈ ξ)
      left_inv := fun f => by funext i; cases h : f i <;> simp [h]
      right_inv := fun ξ => by ext i; simp }
  rw [← Fintype.sum_equiv e (fun f =>
      q_data ^ (Finset.univ.filter fun i : Fin n => (false : Bool) ≠ f i).card *
      (1 - q_data) ^ (Fintype.card (Fin n) -
        (Finset.univ.filter fun i : Fin n => (false : Bool) ≠ f i).card))
      (termReadoutProb q_data)]
  · exact bernoulli_vec_sum_one q_data (fun _ : Fin n => false)
  · intro f
    unfold termReadoutProb
    have hcard : (e f).card = (Finset.univ.filter fun i : Fin n => (false : Bool) ≠ f i).card := by
      congr 1; ext i; cases f i <;> simp [e]
    rw [hcard, Fintype.card_fin]

/-- Effective terminal error `E_tot = E_{K+1} ∆ ξ` after destructive data-qubit readout error `ξ`. -/
def effTerminalErr {n T : ℕ} (Z : Fin n → Fin T → Bool) (ξ : Finset (Fin n)) : Finset (Fin n) :=
  symmDiff (terminalErr Z) ξ

/-- Effective cumulative syndrome record with ideal intermediate syndromes and `ξ`-shifted
terminal syndrome. -/
def effCumSyndromeRecord {K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) (ξ : Finset (Fin n)) :
    Fin (K + 1) → Fin r → Bool :=
  fun t => if t = Fin.last K then C.syndrome (effTerminalErr Z ξ) else cumSyndromeRecord C Z t

lemma effCumSyndromeRecord_last {K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) (ξ : Finset (Fin n)) :
    effCumSyndromeRecord C Z ξ (Fin.last K) = C.syndrome (effTerminalErr Z ξ) := by
  simp [effCumSyndromeRecord]

lemma effCumSyndromeRecord_interFlipCount {K : ℕ} (Z : Fin n → Fin (K + 1) → Bool)
    (ξ : Finset (Fin n)) (y : Fin (K + 1) → Fin r → Bool) :
    interFlipCount (effCumSyndromeRecord C Z ξ) y = interFlipCount (cumSyndromeRecord C Z) y := by
  unfold interFlipCount
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [effCumSyndromeRecord, Fin.castSucc_ne_last t]

/-- Observed logical class `ℓ(E_{K+1} ∆ ξ ∆ ref)` relative to `ref`. -/
def effTrajClass {T : ℕ} (ref : Finset (Fin n))
    (Z : Fin n → Fin T → Bool) (ξ : Finset (Fin n)) : Option C.LogicalClass :=
  if h : C.inKer (symmDiff (effTerminalErr Z ξ) ref) then some (C.classOf _ h) else none

/-- Full `(K + 1)`-round joint mass table under simultaneous intermediate check-readout noise `q`
and destructive terminal data-qubit readout noise `q_data`. -/
noncomputable def noisyTermJointMass (K : ℕ) (p v q q_data : ℝ)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Zξ ∈ Finset.univ.filter (fun Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n) =>
      C.syndrome (effTerminalErr Zξ.1 Zξ.2) = y (Fin.last K) ∧
      effTrajClass C (noisyRefCorr C P K y) Zξ.1 Zξ.2 = some ℓ),
    multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb q_data Zξ.2 *
      noisyReadoutProb q (effCumSyndromeRecord C Zξ.1 Zξ.2) y

lemma noisyTermJointMass_nonneg {K : ℕ} (hK : 2 ≤ K) {p v q q_data : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqd0 : 0 ≤ q_data) (hqd1 : q_data ≤ 1)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) :
    0 ≤ noisyTermJointMass C P K p v q q_data y ℓ :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 _)
      (termReadoutProb_nonneg hqd0 hqd1 _)) (noisyReadoutProb_nonneg hq0 hq1 _ _)

/-- `K`-round cumulative syndrome marginal under simultaneous intermediate readout noise `q` and
destructive terminal data-qubit readout noise `q_data` at round `K + 1`: because `ξ` acts only at
round `K + 1`, the first `K` rounds have the EXACT same distribution as `noisyKRoundDistOfLaw`, so
exact `K`-round observational indistinguishability is preserved for ALL `(q, q_data)`. -/
theorem noisyTerm_k_round_indistinguishability {K : ℕ} (WA WB : WaitingTimeLaw) (q q_data : ℝ)
    (hK_eq : ∀ Z : Fin n → Fin K → Bool,
      multiWordProb WA.rate (returnProb WA.pmf) Z =
      multiWordProb WB.rate (returnProb WB.pmf) Z)
    (yK : Fin K → Fin r → Bool) :
    (∑ ξ : Finset (Fin n), termReadoutProb q_data ξ * noisyKRoundDistOfLaw C K WA q yK) =
    (∑ ξ : Finset (Fin n), termReadoutProb q_data ξ * noisyKRoundDistOfLaw C K WB q yK) := by
  simp_rw [← Finset.sum_mul, sum_termReadoutProb_eq_one, one_mul]
  exact noisy_k_round_indistinguishability C WA WB q hK_eq yK

/-! ### 2. Single-qubit-initialized witness record & mandatory readout barrier -/

/-- Terminal-readout witness cumulative syndrome record
`σ̃_term* = (H_Z e_{S₂}, …, H_Z e_{S₂}, H_Z e_R)`. -/
def termWitnessRecord (K : ℕ) : Fin (K + 1) → Fin r → Bool :=
  fun t => if t = Fin.last K then C.syndrome P.R else C.syndrome P.S₂

lemma termWitnessRecord_last (K : ℕ) :
    termWitnessRecord C P K (Fin.last K) = C.syndrome P.R := by
  simp [termWitnessRecord]

lemma noisyRefCorr_termWitness (K : ℕ) :
    noisyRefCorr C P K (termWitnessRecord C P K) = P.S₁ ∪ P.S₂ := by
  classical
  unfold noisyRefCorr
  rw [termWitnessRecord_last, if_pos rfl]

/-- **Theorem S7, Step 1 — Mandatory intermediate readout barrier**:
no subset `E ⊆ U` of any weight-`m` support `U ∈ U_m` can reproduce `s_0 = H_Z e_{S₂}`. -/
theorem term_muMin_barrier {U : Finset (Fin n)} (hU : U ∈ weightMSupports C P)
    {E : Finset (Fin n)} (hEU : E ⊆ U) :
    C.syndrome E ≠ C.syndrome P.S₂ := by
  intro heq
  have hUcard : U.card = C.halfDist := (Finset.mem_filter.mp hU).2.1
  have hEcard : E.card ≤ C.halfDist := hUcard ▸ Finset.card_le_card hEU
  have hm := C.halfDist_pos
  -- `g := E ∆ S₂ ∈ ker H_Z` has weight `≤ m + 1 < 2m + 1`, so `g ∈ stabX`
  have hg_ker : C.inKer (symmDiff E P.S₂) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp heq
  have hg_lt : (symmDiff E P.S₂).card < 2 * C.halfDist + 1 := by
    have hle := card_symmDiff_le_add E P.S₂
    rw [P.card_S₂] at hle; omega
  have hg_stab : symmDiff E P.S₂ ∈ C.stabX := C.mem_stabX_of_inKer_of_card_lt hg_ker hg_lt
  -- `E` must be nonempty, else `S₂ ∈ stabX` contradicts `no_weight_one_stab`
  have hE_pos : 1 ≤ E.card := by
    by_contra h0
    have hE_emp : E = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hE_emp, symmDiff_empty_left] at hg_stab
    exact C.no_weight_one_stab P.S₂ hg_stab P.card_S₂
  -- `h := (U \ E) ∆ S₁ ∈ ker H_Z` has weight `≤ (m - 1) + m = 2m - 1 < 2m + 1`, so `h ∈ stabX`
  obtain ⟨hUker, hUbarL⟩ := weightMSupports_class_barL C P hU
  have hdecomp : symmDiff (symmDiff E P.S₂) (symmDiff (U \ E) P.S₁) = symmDiff U (P.S₁ ∪ P.S₂) := by
    have hEU_eq : symmDiff E (U \ E) = U := by
      rw [symmDiff_eq_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hEU]
    have h21_eq : symmDiff P.S₂ P.S₁ = P.S₁ ∪ P.S₂ := by
      rw [symmDiff_comm, symmDiff_eq_union_of_disjoint P.disj_12]
    rw [symmDiff_four, hEU_eq, h21_eq]
  have hh_ker : C.inKer (symmDiff (U \ E) P.S₁) := by
    have heq2 : symmDiff (U \ E) P.S₁ = symmDiff (symmDiff E P.S₂) (symmDiff U (P.S₁ ∪ P.S₂)) := by
      rw [← hdecomp, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
    rw [heq2]; exact C.inKer_symmDiff hg_ker hUker
  have hh_lt : (symmDiff (U \ E) P.S₁).card < 2 * C.halfDist + 1 := by
    have hle := card_symmDiff_le_add (U \ E) P.S₁
    have hsdiff : (U \ E).card = C.halfDist - E.card := by
      rw [Finset.card_sdiff_of_subset hEU, hUcard]
    rw [hsdiff, P.card_S₁] at hle; omega
  have hh_stab : symmDiff (U \ E) P.S₁ ∈ C.stabX := C.mem_stabX_of_inKer_of_card_lt hh_ker hh_lt
  have hU_stab : symmDiff U (P.S₁ ∪ P.S₂) ∈ C.stabX :=
    hdecomp ▸ C.symmDiff_mem_stabX _ hg_stab _ hh_stab
  have hzero : C.classOf _ hUker = C.zeroClass := (C.classOf_eq_zeroClass_iff hUker).mpr hU_stab
  exact C.barLClass_ne_zeroClass (hUbarL.symm.trans hzero)

/-- S3(i). The final syndrome and cost at most m force an intermediate
readout error in *each* round, even when the destructive readout is noisy. -/
lemma term_weightM_each_flip {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} {ξ : Finset (Fin n)}
    (hadm : isCSSDeadTimeTraj Z) (hw : trajWeight Z + ξ.card ≤ C.halfDist)
    (hsyn : C.syndrome (effTerminalErr Z ξ) = C.syndrome P.R) :
    ∀ t : Fin K, 1 ≤ flipCount (cumSyndromeRecord C Z t.castSucc)
      (termWitnessRecord C P K t.castSucc) := by
  have hge := card_ge_halfDist_of_syndrome_R C P hsyn
  have hle_tot : (effTerminalErr Z ξ).card ≤ C.halfDist := by
    calc (effTerminalErr Z ξ).card
        ≤ (terminalErr Z).card + ξ.card := card_symmDiff_le_add _ _
      _ ≤ trajWeight Z + ξ.card := Nat.add_le_add_right (card_terminalErr_le_trajWeight hK hadm) _
      _ ≤ C.halfDist := hw
  have hcard_eq : (effTerminalErr Z ξ).card = C.halfDist := by omega
  have hUmem : effTerminalErr Z ξ ∈ weightMSupports C P := by
    simp [weightMSupports, hcard_eq, hsyn]
  -- Equality forces `terminalErr Z ⊆ effTerminalErr Z ξ` and `cumErr Z t ⊆ terminalErr Z`!
  have hterm_eq : (terminalErr Z).card = trajWeight Z := by
    have h1 := card_symmDiff_le_add (terminalErr Z) ξ
    have h2 := card_terminalErr_le_trajWeight hK hadm
    unfold effTerminalErr at hcard_eq
    omega
  have hdisj_Tξ : Disjoint (terminalErr Z) ξ := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have hsd := card_symmDiff_add_two_mul_inter (terminalErr Z) ξ
    unfold effTerminalErr at hcard_eq
    have : (terminalErr Z ∩ ξ).card = 0 := by omega
    exact Finset.card_eq_zero.mp this
  have hT_sub : terminalErr Z ⊆ effTerminalErr Z ξ := by
    unfold effTerminalErr
    rw [symmDiff_eq_union_of_disjoint hdisj_Tξ]
    exact Finset.subset_union_left
  -- Since `(terminalErr Z).card = trajWeight Z`, `cumErr Z t ⊆ terminalErr Z` for all `t`!
  obtain ⟨hdisj_AB, hdisj_int, _, _⟩ := multiWordProb_cssDeadTime_exact hK 0 0 hadm
  set S_all := (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)) ∪ (interiorRounds K).biUnion (roundSupp Z)
  have hsub_all : terminalErr Z ⊆ S_all := by
    intro q hq
    simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp Z t).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hq
    rcases hne with ⟨t, ht⟩
    have hqt : q ∈ roundSupp Z t := (Finset.mem_filter.mp ht).2
    by_cases ht0 : t = 0
    · subst ht0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqt)
    · by_cases htL : t = Fin.last K
      · subst htL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqt)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, by simp [interiorRounds, ht0, htL], hqt⟩)
  have hdisj_U : Disjoint (roundSupp Z 0 ∪ roundSupp Z (Fin.last K))
      ((interiorRounds K).biUnion (roundSupp Z)) := by
    rw [Finset.disjoint_biUnion_right]; exact hdisj_AB
  have hcard_all : S_all.card = trajWeight Z := by
    rw [Finset.card_union_of_disjoint hdisj_U,
      Finset.card_biUnion fun t₁ ht₁ t₂ ht₂ hne => hdisj_int t₁ ht₁ t₂ ht₂ hne]
    rfl
  have heq_all : terminalErr Z = S_all := Finset.eq_of_subset_of_card_le hsub_all (by omega)
  have hcum_sub : ∀ t : Fin (K + 1), cumErr Z t ⊆ effTerminalErr Z ξ := by
    intro t q hq
    apply hT_sub
    rw [heq_all]
    simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t).filter fun τ => q ∈ roundSupp Z τ).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hq
    rcases hne with ⟨τ, hτ⟩
    have hqτ : q ∈ roundSupp Z τ := (Finset.mem_filter.mp hτ).2
    by_cases hτ0 : τ = 0
    · subst hτ0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqτ)
    · by_cases hτL : τ = Fin.last K
      · subst hτL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqτ)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨τ, by simp [interiorRounds, hτ0, hτL], hqτ⟩)
  intro t
  have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
  simp only [cumSyndromeRecord, termWitnessRecord, if_neg hne]
  exact (flipCount_pos_iff _ _).mpr (term_muMin_barrier C P hUmem (hcum_sub t.castSucc))

/-- Every history `(Z, ξ)` with `trajWeight Z + ξ.card = m` matching `s_fin` has
`interFlipCount ≥ K`. -/
lemma term_weightM_interFlipCount_ge {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} {ξ : Finset (Fin n)}
    (hadm : isCSSDeadTimeTraj Z) (hw : trajWeight Z + ξ.card = C.halfDist)
    (hsyn : C.syndrome (effTerminalErr Z ξ) = C.syndrome P.R) :
    K ≤ interFlipCount (effCumSyndromeRecord C Z ξ) (termWitnessRecord C P K) := by
  rw [effCumSyndromeRecord_interFlipCount]
  calc K = ∑ _t : Fin K, 1 := by simp
    _ ≤ ∑ t : Fin K, flipCount (cumSyndromeRecord C Z t.castSucc) (termWitnessRecord C P K t.castSucc) :=
        Finset.sum_le_sum fun t _ => term_weightM_each_flip C P hK hadm hw.le hsyn t

/-! ### 3. Complete leading-order enumeration (`|U| + |ξ| = m + 1`, zero readout flips) -/

lemma cumErr_zero_eq {K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) :
    cumErr Z (0 : Fin (K + 1)) = roundSupp Z 0 := by
  unfold cumErr
  have hf : (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ (0 : Fin (K + 1))) = insert 0 ∅ := by
    ext τ; simp
  rw [hf, totalSymmDiff_insert (Finset.notMem_empty 0), totalSymmDiff_empty, symmDiff_empty_right]

lemma cumErr_succ_eq {K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) (t : Fin K) :
    cumErr Z t.succ = symmDiff (roundSupp Z t.succ) (cumErr Z t.castSucc) := by
  unfold cumErr
  have hnot : t.succ ∉ Finset.univ.filter (fun τ : Fin (K + 1) => τ ≤ t.castSucc) := by
    simp [Fin.le_iff_val_le_val]
  have hf : (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.succ) =
      insert t.succ (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [hf, totalSymmDiff_insert hnot]

/-- **Theorem S7, Step 2 — Interior-fault exclusion**:
every dead-time history `(Z, ξ)` with `trajWeight Z + ξ.card = m + 1` matching `σ̃_term*` with zero
intermediate readout flips has zero interior faults (`roundSupp Z t = ∅` for all `t ∈ interiorRounds K`). -/
theorem term_no_interior_at_lead {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} {ξ : Finset (Fin n)}
    (_hadm : isCSSDeadTimeTraj Z) (hw : trajWeight Z + ξ.card = C.halfDist + 1)
    (hsyn : C.syndrome (effTerminalErr Z ξ) = C.syndrome P.R)
    (hfl : interFlipCount (effCumSyndromeRecord C Z ξ) (termWitnessRecord C P K) = 0) :
    ∀ t ∈ interiorRounds K, roundSupp Z t = ∅ := by
  rw [effCumSyndromeRecord_interFlipCount, interFlipCount_eq_zero_iff] at hfl
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hround0 : C.syndrome (roundSupp Z 0) = C.syndrome P.S₂ := by
    have h0 := hfl ⟨0, by omega⟩
    have hcast : (⟨0, by omega⟩ : Fin K).castSucc = (0 : Fin (K + 1)) := rfl
    rw [hcast] at h0
    simpa [cumSyndromeRecord, cumErr_zero_eq, termWitnessRecord, h0ne] using h0
  have hA_pos : 1 ≤ (roundSupp Z 0).card := by
    by_contra h0
    have hA0 : roundSupp Z 0 = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hA0] at hround0
    have hker : C.inKer P.S₂ := by
      rw [C.inKer_iff_syndrome_zero, ← hround0]
      exact (C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty
    exact C.no_weight_one_ker hker P.card_S₂
  -- Every interior round `t` has `roundSupp Z t ∈ ker H_Z` and card `≤ m < d_X`, hence `∈ stabX`!
  have hint_stab : ∀ t ∈ interiorRounds K, roundSupp Z t ∈ C.stabX := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
    have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
    obtain ⟨t', ht'eq⟩ := Fin.exists_succ_eq.mpr ht0
    have ht_lt : t.val < K := by
      have := t.isLt
      have hne : t.val ≠ K := fun hv => htL (Fin.ext hv)
      omega
    let t_fin : Fin K := ⟨t.val, ht_lt⟩
    have hcur := hfl t_fin
    have hprev := hfl t'
    have ht_cast : t_fin.castSucc = t := Fin.ext rfl
    rw [ht_cast] at hcur
    have hprev_ne : t'.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t'
    simp only [cumSyndromeRecord, termWitnessRecord, if_neg htL] at hcur
    simp only [cumSyndromeRecord, termWitnessRecord, if_neg hprev_ne] at hprev
    have hker : C.inKer (roundSupp Z t) := by
      rw [C.inKer_iff_syndrome_zero]
      funext j
      have hstep := congrFun (C.syndrome_symmDiff (roundSupp Z t'.succ) (cumErr Z t'.castSucc)) j
      rw [← cumErr_succ_eq Z t', ht'eq] at hstep
      have hc := congrFun hcur j
      have hp := congrFun hprev j
      rw [hc, hp] at hstep
      cases ha : C.syndrome (roundSupp Z t) j <;> cases hb : C.syndrome P.S₂ j <;> simp_all
    have hcard_le : (roundSupp Z t).card ≤ C.halfDist := by
      have h1 : (roundSupp Z t).card ≤ ∑ τ ∈ interiorRounds K, (roundSupp Z τ).card :=
        Finset.single_le_sum (f := fun τ => (roundSupp Z τ).card) (fun _ _ => Nat.zero_le _) ht
      have h2 : (roundSupp Z 0).card ≤ (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card :=
        Finset.card_le_card Finset.subset_union_left
      unfold trajWeight at hw
      omega
    exact C.mem_stabX_of_inKer_of_card_lt hker (by omega)
  -- Suppose some interior round `t₀` is nonempty ⇒ `|(roundSupp Z t₀)| ≥ 2` ⇒ `E' := effTerminalErr ∆ (⨁ int)` has weight `≤ m - 1` yet syndrome `s_fin`, contradiction!
  intro t₀ ht₀
  by_contra hne
  have ht0_ge2 : 2 ≤ (roundSupp Z t₀).card := by
    have hne0 : (roundSupp Z t₀).card ≠ 0 := fun h => hne (Finset.card_eq_zero.mp h)
    have hne1 : (roundSupp Z t₀).card ≠ 1 := C.no_weight_one_stab _ (hint_stab t₀ ht₀)
    omega
  -- Express `terminalErr Z = symmDiff (symmDiff (roundSupp Z 0) (roundSupp Z (last K))) (totalSymmDiff (interiorRounds K) (roundSupp Z))`
  let intSum := totalSymmDiff (interiorRounds K) (roundSupp Z)
  have hintSum_stab : intSum ∈ C.stabX :=
    C.totalSymmDiff_mem_stabX (interiorRounds K) (roundSupp Z) hint_stab
  have hterm_decomp : terminalErr Z =
      symmDiff (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))) intSum := by
    have h0ne' : (0 : Fin (K + 1)) ≠ Fin.last K := h0ne
    have huniv_eq : (Finset.univ : Finset (Fin (K + 1))) =
        insert 0 (insert (Fin.last K) (interiorRounds K)) := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter, true_and, true_iff]
      tauto
    have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by
      simp [interiorRounds, h0ne']
    have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
    unfold terminalErr
    rw [huniv_eq, totalSymmDiff_insert hnot0, totalSymmDiff_insert hnotL, symmDiff_assoc]
  let E' := symmDiff (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))) ξ
  have hE'_eq : E' = symmDiff (effTerminalErr Z ξ) intSum := by
    unfold effTerminalErr
    rw [hterm_decomp]
    dsimp only [E']
    symm
    rw [symmDiff_assoc, symmDiff_comm ξ intSum, ← symmDiff_assoc, symmDiff_symmDiff_cancel_right]
  have hE'_syn : C.syndrome E' = C.syndrome P.R := by
    rw [hE'_eq, C.syndrome_symmDiff, (C.inKer_iff_syndrome_zero _).mp (C.stabX_subset_ker _ hintSum_stab)]
    funext j; simp [hsyn]
  have hE'_ge := card_ge_halfDist_of_syndrome_R C P hE'_syn
  have hE'_le : E'.card ≤ (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card + ξ.card := by
    calc E'.card
        ≤ (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card + ξ.card := card_symmDiff_le_add _ _
      _ ≤ (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card + ξ.card := by
          have h1 := card_union_eq_symmDiff_add_inter (roundSupp Z 0) (roundSupp Z (Fin.last K))
          omega
  have hint_sum_ge : 2 ≤ ∑ t ∈ interiorRounds K, (roundSupp Z t).card :=
    le_trans ht0_ge2 (Finset.single_le_sum (f := fun t => (roundSupp Z t).card) (fun _ _ => Nat.zero_le _) ht₀)
  unfold trajWeight at hw
  omega

/-- **Theorem S7, Step 3 — Complete leading-order logical-class separation**:
every dead-time leading history `(Z, ξ)` (`trajWeight Z + ξ.card = m + 1`, zero readout flips)
has zero interior faults, `|A ∩ B| ∈ {0, 1}`, and:
- if `|A ∩ B| = 0`, then `1 ≤ |A| + |B|` and `effTrajClass = some C.zeroClass`;
- if `|A ∩ B| = 1`, then `effTrajClass = some C.barLClass`.
No other logical class `ℓ ∉ {0, ℓ(Lbar)}` receives ANY order-`p^{m+1}` history! -/
theorem term_lead_class_separation {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} {ξ : Finset (Fin n)}
    (hadm : isCSSDeadTimeTraj Z) (hw : trajWeight Z + ξ.card = C.halfDist + 1)
    (hsyn : C.syndrome (effTerminalErr Z ξ) = C.syndrome P.R)
    (hfl : interFlipCount (effCumSyndromeRecord C Z ξ) (termWitnessRecord C P K) = 0) :
    let A := roundSupp Z 0
    let B := roundSupp Z (Fin.last K)
    (∀ t ∈ interiorRounds K, roundSupp Z t = ∅) ∧
    ((A ∩ B = ∅ ∧ 1 ≤ A.card ∧
      effTrajClass C (noisyRefCorr C P K (termWitnessRecord C P K)) Z ξ = some C.zeroClass) ∨
     ((A ∩ B).card = 1 ∧
      effTrajClass C (noisyRefCorr C P K (termWitnessRecord C P K)) Z ξ = some C.barLClass)) := by
  have hint := term_no_interior_at_lead C P hK hadm hw hsyn hfl
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hterm_eq : terminalErr Z = symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K)) := by
    have huniv_eq : (Finset.univ : Finset (Fin (K + 1))) =
        insert 0 (insert (Fin.last K) (interiorRounds K)) := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_insert, interiorRounds, Finset.mem_filter, true_and, true_iff]
      tauto
    have hnot0 : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by
      simp [interiorRounds, h0ne]
    have hnotL : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
    have hint_emp : totalSymmDiff (interiorRounds K) (roundSupp Z) = ∅ := by
      ext q; simp only [totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have hfilt : (interiorRounds K).filter (fun t => q ∈ roundSupp Z t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro t ht; simp [hint t ht]
      rw [hfilt]; simp
    unfold terminalErr
    rw [huniv_eq, totalSymmDiff_insert hnot0, totalSymmDiff_insert hnotL, hint_emp, symmDiff_empty_right]
  have hint_sum0 : ∑ t ∈ interiorRounds K, (roundSupp Z t).card = 0 :=
    Finset.sum_eq_zero fun t ht => by simp [hint t ht]
  have hAB_ξ : (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card + ξ.card = C.halfDist + 1 := by
    unfold trajWeight at hw; omega
  set A := roundSupp Z 0
  set B := roundSupp Z (Fin.last K)
  have hE_ge := card_ge_halfDist_of_syndrome_R C P hsyn
  have hE_le : (effTerminalErr Z ξ).card + (A ∩ B).card ≤ C.halfDist + 1 := by
    have h1 : (effTerminalErr Z ξ).card ≤ (symmDiff A B).card + ξ.card := by
      unfold effTerminalErr; rw [hterm_eq]; exact card_symmDiff_le_add _ _
    have h2 := card_union_eq_symmDiff_add_inter A B
    omega
  have hinter_le1 : (A ∩ B).card ≤ 1 := by omega
  -- Intermediate round 0 gives `C.syndrome A = C.syndrome P.S₂` and `1 ≤ A.card`
  rw [effCumSyndromeRecord_interFlipCount, interFlipCount_eq_zero_iff] at hfl
  have hA_syn : C.syndrome A = C.syndrome P.S₂ := by
    have h0 := hfl ⟨0, by omega⟩
    have hcast : (⟨0, by omega⟩ : Fin K).castSucc = (0 : Fin (K + 1)) := rfl
    rw [hcast] at h0
    simpa [cumSyndromeRecord, cumErr_zero_eq, termWitnessRecord, h0ne, A] using h0
  have hA_pos : 1 ≤ A.card := by
    by_contra h0
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hA0] at hA_syn
    have hker : C.inKer P.S₂ := by
      rw [C.inKer_iff_syndrome_zero, ← hA_syn]
      exact (C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty
    exact C.no_weight_one_ker hker P.card_S₂
  refine ⟨hint, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinter_le1 with h0 | h1
  · -- Case 2: `A ∩ B = ∅` ⇒ MUST lie in class `0`!
    left
    have hinter_emp : A ∩ B = ∅ := Finset.card_eq_zero.mp h0
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hinter_emp
    have hAB_card : A.card + B.card + ξ.card = C.halfDist + 1 := by
      rw [Finset.card_union_of_disjoint hdisj] at hAB_ξ; exact hAB_ξ
    -- `h := (B ∆ ξ) ∆ S₁ ∈ ker H_Z` has weight `≤ (m + 1 - |A|) + m ≤ 2m < d_X`, so `h ∈ stabX`!
    have hBξ_syn : C.syndrome (symmDiff B ξ) = C.syndrome P.S₁ := by
      have h12_R : C.syndrome (P.S₁ ∪ P.S₂) = C.syndrome P.R := by
        rw [C.syndrome_eq_iff_symmDiff_inKer, WitnessPartition_symmDiff_12_R]; exact C.minLogical_inKer
      have hE_eq : effTerminalErr Z ξ = symmDiff A (symmDiff B ξ) := by
        unfold effTerminalErr; rw [hterm_eq, symmDiff_assoc]
      rw [hE_eq, C.syndrome_symmDiff, hA_syn] at hsyn
      funext j
      have hj := congrFun hsyn j
      have h12j := congrFun h12_R j
      rw [← symmDiff_eq_union_of_disjoint P.disj_12, C.syndrome_symmDiff] at h12j
      cases a : C.syndrome P.S₂ j <;> cases b : C.syndrome (symmDiff B ξ) j <;>
        cases c : C.syndrome P.S₁ j <;> simp_all
    have hh_ker : C.inKer (symmDiff (symmDiff B ξ) P.S₁) :=
      (C.syndrome_eq_iff_symmDiff_inKer _ _).mp hBξ_syn
    have hh_lt : (symmDiff (symmDiff B ξ) P.S₁).card < 2 * C.halfDist + 1 := by
      have h1 := card_symmDiff_le_add (symmDiff B ξ) P.S₁
      have h2 := card_symmDiff_le_add B ξ
      rw [P.card_S₁] at h1; omega
    have hh_stab : symmDiff (symmDiff B ξ) P.S₁ ∈ C.stabX :=
      C.mem_stabX_of_inKer_of_card_lt hh_ker hh_lt
    -- `B.card + ξ.card ≥ 1`, else `S₁ ∈ stabX`, giving logical `S₂ ∪ R` of weight `m + 1 < d_X`!
    have hBξ_pos : 1 ≤ B.card + ξ.card := by
      by_contra h0'
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
      have hξ0 : ξ = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hB0, hξ0, symmDiff_empty_left, symmDiff_empty_left] at hh_stab
      have hL' : symmDiff C.minLogical P.S₁ = P.S₂ ∪ P.R := by
        have hdj : Disjoint P.S₁ (P.S₂ ∪ P.R) := Finset.disjoint_union_right.mpr ⟨P.disj_12, P.disj_1R⟩
        rw [← P.union_eq, Finset.union_assoc, ← symmDiff_eq_union_of_disjoint hdj]
        ext x; simp only [Finset.mem_symmDiff]; tauto
      have hker' : C.inKer (P.S₂ ∪ P.R) := by
        rw [← hL']; exact C.inKer_symmDiff C.minLogical_inKer (C.stabX_subset_ker _ hh_stab)
      have hnot' : P.S₂ ∪ P.R ∉ C.stabX := by
        intro hmem
        have hc : symmDiff (P.S₂ ∪ P.R) P.S₁ = C.minLogical := by
          rw [← hL']; ext x; simp only [Finset.mem_symmDiff]; tauto
        exact C.minLogical_not_mem_stabX (hc ▸ C.symmDiff_mem_stabX _ hmem _ hh_stab)
      have hd := C.dist_le (P.S₂ ∪ P.R) hker' hnot'
      have hcard' : (P.S₂ ∪ P.R).card ≤ 1 + C.halfDist := by
        calc (P.S₂ ∪ P.R).card ≤ P.S₂.card + P.R.card := Finset.card_union_le _ _
          _ = 1 + C.halfDist := by rw [P.card_S₂, P.card_R]
      have hm := C.halfDist_pos; omega
    -- Hence `A.card ≤ m`, so `g := A ∆ S₂ ∈ ker H_Z` has weight `≤ m + 1 < 2m + 1`, so `g ∈ stabX`!
    have hg_ker : C.inKer (symmDiff A P.S₂) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp hA_syn
    have hg_lt : (symmDiff A P.S₂).card < 2 * C.halfDist + 1 := by
      have h1 := card_symmDiff_le_add A P.S₂
      rw [P.card_S₂] at h1; have hm := C.halfDist_pos; omega
    have hg_stab : symmDiff A P.S₂ ∈ C.stabX := C.mem_stabX_of_inKer_of_card_lt hg_ker hg_lt
    -- Therefore `E_tot ∆ (S₁ ∪ S₂) = g ∆ h ∈ stabX` ⇒ `effTrajClass = some zeroClass`!
    have htot_eq : symmDiff (effTerminalErr Z ξ) (P.S₁ ∪ P.S₂) =
        symmDiff (symmDiff A P.S₂) (symmDiff (symmDiff B ξ) P.S₁) := by
      unfold effTerminalErr
      rw [hterm_eq, symmDiff_assoc A B ξ, ← symmDiff_eq_union_of_disjoint P.disj_12, symmDiff_comm P.S₁ P.S₂]
      exact symmDiff_four A (symmDiff B ξ) P.S₂ P.S₁
    have htot_stab : symmDiff (effTerminalErr Z ξ) (P.S₁ ∪ P.S₂) ∈ C.stabX :=
      htot_eq ▸ C.symmDiff_mem_stabX _ hg_stab _ hh_stab
    refine ⟨hinter_emp, hA_pos, ?_⟩
    rw [noisyRefCorr_termWitness]
    unfold effTrajClass
    have hker : C.inKer (symmDiff (effTerminalErr Z ξ) (P.S₁ ∪ P.S₂)) :=
      C.stabX_subset_ker _ htot_stab
    rw [dif_pos hker]
    congr 1
    exact (C.classOf_eq_zeroClass_iff hker).mpr htot_stab
  · -- Case 1: `(A ∩ B).card = 1` ⇒ `|(effTerminalErr Z ξ)| = m` ⇒ `∈ weightMSupports` ⇒ `barLClass`!
    right
    have hcard_m : (effTerminalErr Z ξ).card = C.halfDist := by omega
    have hUmem : effTerminalErr Z ξ ∈ weightMSupports C P := by
      simp [weightMSupports, hcard_m, hsyn]
    obtain ⟨hker, hbar⟩ := weightMSupports_class_barL C P hUmem
    refine ⟨h1, ?_⟩
    rw [noisyRefCorr_termWitness]
    unfold effTrajClass
    rw [dif_pos hker, hbar]

/-! ### 4. Complete leading polynomials `P_0^term`, `P_L^term` & boundary signs -/

/-- Complete finite set of order-`p^{m+1}` histories `(Z, ξ)` contributing to class `0` on `σ̃_term*`. -/
def termLeadZeroSet (K : ℕ) : Finset ((Fin n → Fin (K + 1) → Bool) × Finset (Fin n)) :=
  Finset.univ.filter fun Zξ =>
    isCSSDeadTimeTraj Zξ.1 ∧
    trajWeight Zξ.1 + Zξ.2.card = C.halfDist + 1 ∧
    C.syndrome (effTerminalErr Zξ.1 Zξ.2) = C.syndrome P.R ∧
    interFlipCount (effCumSyndromeRecord C Zξ.1 Zξ.2) (termWitnessRecord C P K) = 0 ∧
    roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K) = ∅

/-- Complete finite set of order-`p^{m+1}` histories `(Z, ξ)` contributing to class `ℓ(Lbar)` on
`σ̃_term*`. -/
def termLeadBarLSet (K : ℕ) : Finset ((Fin n → Fin (K + 1) → Bool) × Finset (Fin n)) :=
  Finset.univ.filter fun Zξ =>
    isCSSDeadTimeTraj Zξ.1 ∧
    trajWeight Zξ.1 + Zξ.2.card = C.halfDist + 1 ∧
    C.syndrome (effTerminalErr Zξ.1 Zξ.2) = C.syndrome P.R ∧
    interFlipCount (effCumSyndromeRecord C Zξ.1 Zξ.2) (termWitnessRecord C P K) = 0 ∧
    (roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K)).card = 1

/-- Exact leading polynomial `P_0^term(v; c_data)` for class `0` on `σ̃_term*`. -/
def P0_term (K : ℕ) (c_data v : ℝ) : ℝ :=
  ∑ Zξ ∈ termLeadZeroSet C P K,
    c_data ^ Zξ.2.card * (1 - v) ^ (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card

/-- Exact leading polynomial `P_{ℓ(Lbar)}^term(v; c_data)` for class `ℓ(Lbar)` on `σ̃_term*`. -/
def PL_term (K : ℕ) (c_data v : ℝ) : ℝ :=
  v * ∑ Zξ ∈ termLeadBarLSet C P K,
    c_data ^ Zξ.2.card * (1 - v) ^ (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card

/-- Complete limiting margin `F^term(v; c_data) = P_L^term(v; c_data) - P_0^term(v; c_data)`. -/
def termLimitingMargin (K : ℕ) (c_data v : ℝ) : ℝ :=
  PL_term C P K c_data v - P0_term C P K c_data v

/-- **Theorem S7, Step 4 — Boundary signs of the complete leading polynomials**:
for EVERY `c_data > 0`:
- `P_0^term(0; c_data) ≥ c_data^m > 0` and `P_L^term(0; c_data) = 0`, so `F^term(0; c_data) < 0`;
- `P_0^term(1; c_data) = 0` and `P_L^term(1; c_data) ≥ c_data^m > 0`, so `F^term(1; c_data) > 0`.
Consequently `F^term` has a sign-change root in `(0, 1)` and is strictly positive on a nonempty
open interval `(v_*, 1)`. -/
theorem term_boundary_signs {K : ℕ} (hK : 2 ≤ K) {c_data : ℝ} (hc : 0 < c_data) :
    c_data ^ C.halfDist ≤ P0_term C P K c_data 0 ∧
    PL_term C P K c_data 0 = 0 ∧
    P0_term C P K c_data 1 = 0 ∧
    c_data ^ C.halfDist ≤ PL_term C P K c_data 1 ∧
    termLimitingMargin C P K c_data 0 < 0 ∧
    0 < termLimitingMargin C P K c_data 1 ∧
    (∃ v0 ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo v0 1, 0 < termLimitingMargin C P K c_data v) := by
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  -- Canonical class-0 witness `(Z₀, P.S₁)` with `A = S₂, B = ∅, ξ = S₁`
  let Z0 : Fin n → Fin (K + 1) → Bool := fun q t => if t = 0 then decide (q ∈ P.S₂) else false
  have hZ0_mem : (Z0, P.S₁) ∈ termLeadZeroSet C P K := by
    have hr0 : roundSupp Z0 0 = P.S₂ := by ext q; simp [roundSupp, Z0]
    have hrL : roundSupp Z0 (Fin.last K) = ∅ := by ext q; simp [roundSupp, Z0, h0ne.symm]
    have hrInt : ∀ t ∈ interiorRounds K, roundSupp Z0 t = ∅ := by
      intro t ht; have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
      ext q; simp [roundSupp, Z0, ht0]
    have hadm : isCSSDeadTimeTraj Z0 := by
      intro q
      by_cases hq : q ∈ P.S₂
      · refine Or.inr (Or.inl ?_)
        have hws : wordSupport (Z0 q) = {0} := by
          ext t; by_cases ht0 : t = 0 <;> simp [wordSupport, Z0, ht0, hq]
        rw [hws, Finset.card_singleton]
      · refine Or.inl ?_; ext t; by_cases ht0 : t = 0 <;> simp [wordSupport, Z0, ht0, hq]
    have hw : trajWeight Z0 + P.S₁.card = C.halfDist + 1 := by
      unfold trajWeight
      rw [hr0, hrL, Finset.union_empty, P.card_S₂, P.card_S₁]
      have hsum0 : ∑ t ∈ interiorRounds K, (roundSupp Z0 t).card = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [hrInt t ht]
      omega
    have hterm : terminalErr Z0 = P.S₂ := by
      ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hf : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp Z0 t) =
          if q ∈ P.S₂ then {0} else ∅ := by
        ext t; by_cases ht0 : t = 0 <;> by_cases hq : q ∈ P.S₂ <;> simp [roundSupp, Z0, ht0, hq]
      rw [hf]; by_cases hq : q ∈ P.S₂ <;> simp [hq]
    have hsyn : C.syndrome (effTerminalErr Z0 P.S₁) = C.syndrome P.R := by
      unfold effTerminalErr
      rw [hterm, symmDiff_comm, symmDiff_eq_union_of_disjoint P.disj_12,
        C.syndrome_eq_iff_symmDiff_inKer, WitnessPartition_symmDiff_12_R]
      exact C.minLogical_inKer
    have hfl : interFlipCount (effCumSyndromeRecord C Z0 P.S₁) (termWitnessRecord C P K) = 0 := by
      rw [effCumSyndromeRecord_interFlipCount, interFlipCount_eq_zero_iff]
      intro t
      have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
      simp only [cumSyndromeRecord, termWitnessRecord, if_neg hne]
      congr 1
      ext q; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
          fun τ => q ∈ roundSupp Z0 τ) = if q ∈ P.S₂ then {0} else ∅ := by
        ext τ; by_cases hτ0 : τ = 0 <;> by_cases hq : q ∈ P.S₂ <;> simp [roundSupp, Z0, hτ0, hq]
      rw [hf]; by_cases hq : q ∈ P.S₂ <;> simp [hq]
    simp only [termLeadZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hadm, hw, hsyn, hfl, by rw [hr0, hrL, Finset.inter_empty]⟩
  -- Canonical class-`ℓ(Lbar)` witness `(Z_L, P.R)` with `A = S₂, B = S₂, ξ = R`
  let ZL : Fin n → Fin (K + 1) → Bool :=
    fun q t => if t = 0 ∨ t = Fin.last K then decide (q ∈ P.S₂) else false
  have hZL_mem : (ZL, P.R) ∈ termLeadBarLSet C P K := by
    have hr0 : roundSupp ZL 0 = P.S₂ := by ext q; simp [roundSupp, ZL]
    have hrL : roundSupp ZL (Fin.last K) = P.S₂ := by ext q; simp [roundSupp, ZL]
    have hrInt : ∀ t ∈ interiorRounds K, roundSupp ZL t = ∅ := by
      intro t ht; have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
      have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
      ext q; simp [roundSupp, ZL, ht0, htL]
    have hadm : isCSSDeadTimeTraj ZL := by
      intro q
      by_cases hq : q ∈ P.S₂
      · refine Or.inr (Or.inr ?_)
        ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, ZL]
        by_cases ht : t = 0 ∨ t = Fin.last K <;> simp [ht, hq]
      · refine Or.inl ?_
        ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, ZL]
        by_cases ht : t = 0 ∨ t = Fin.last K <;> simp [ht, hq]
    have hw : trajWeight ZL + P.R.card = C.halfDist + 1 := by
      unfold trajWeight
      rw [hr0, hrL, Finset.union_idempotent, P.card_S₂, P.card_R]
      have hsum0 : ∑ t ∈ interiorRounds K, (roundSupp ZL t).card = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [hrInt t ht]
      omega
    have hterm : terminalErr ZL = ∅ := by
      ext q; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have hf : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp ZL t) =
          if q ∈ P.S₂ then {0, Fin.last K} else ∅ := by
        ext t; by_cases ht : t = 0 ∨ t = Fin.last K <;> by_cases hq : q ∈ P.S₂ <;>
          simp [roundSupp, ZL, ht, hq]
      rw [hf]
      by_cases hq : q ∈ P.S₂
      · rw [if_pos hq, Finset.card_pair h0ne]; omega
      · simp [hq]
    have hsyn : C.syndrome (effTerminalErr ZL P.R) = C.syndrome P.R := by
      unfold effTerminalErr; rw [hterm, symmDiff_empty_left]
    have hfl : interFlipCount (effCumSyndromeRecord C ZL P.R) (termWitnessRecord C P K) = 0 := by
      rw [effCumSyndromeRecord_interFlipCount, interFlipCount_eq_zero_iff]
      intro t
      have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
      simp only [cumSyndromeRecord, termWitnessRecord, if_neg hne]
      congr 1
      ext q; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
          fun τ => q ∈ roundSupp ZL τ) = if q ∈ P.S₂ then {0} else ∅ := by
        ext τ
        have hneL : τ ≤ t.castSucc → τ ≠ Fin.last K := by
          intro hle hL; rw [hL] at hle
          have := Fin.le_iff_val_le_val.mp hle
          simp only [Fin.val_last, Fin.val_castSucc] at this; omega
        by_cases hτ0 : τ = 0
        · subst hτ0; by_cases hq : q ∈ P.S₂ <;> simp [roundSupp, ZL, hq]
        · by_cases hle : τ ≤ t.castSucc
          · by_cases hq : q ∈ P.S₂ <;> simp [roundSupp, ZL, hτ0, hle, hneL hle, hq]
          · by_cases hq : q ∈ P.S₂ <;> simp [roundSupp, ZL, hτ0, hle, hq]
      rw [hf]; by_cases hq : q ∈ P.S₂ <;> simp [hq]
    simp only [termLeadBarLSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hadm, hw, hsyn, hfl, by rw [hr0, hrL, Finset.inter_self, P.card_S₂]⟩
  -- Deduce all four boundary bounds
  have hP0_0 : c_data ^ C.halfDist ≤ P0_term C P K c_data 0 := by
    unfold P0_term
    have hterm_eq : c_data ^ P.S₁.card * (1 - (0 : ℝ)) ^
        (symmDiff (roundSupp Z0 0) (roundSupp Z0 (Fin.last K))).card = c_data ^ C.halfDist := by
      rw [P.card_S₁]; simp
    rw [← hterm_eq]
    exact Finset.single_le_sum
      (f := fun Zξ => c_data ^ Zξ.2.card * (1 - (0 : ℝ)) ^
        (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card)
      (fun _ _ => mul_nonneg (pow_nonneg (le_of_lt hc) _) (pow_nonneg (by norm_num) _)) hZ0_mem
  have hPL_0 : PL_term C P K c_data 0 = 0 := by simp [PL_term]
  have hP0_1 : P0_term C P K c_data 1 = 0 := by
    unfold P0_term
    refine Finset.sum_eq_zero fun Zξ hZξ => ?_
    simp only [termLeadZeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hZξ
    have hsep := term_lead_class_separation C P hK hZξ.1 hZξ.2.1 hZξ.2.2.1 hZξ.2.2.2.1
    have hA_pos : 1 ≤ (roundSupp Zξ.1 0).card := by
      rcases hsep.2 with ⟨_, hAp, _⟩ | ⟨h1, _⟩
      · exact hAp
      · rw [hZξ.2.2.2.2, Finset.card_empty] at h1; omega
    have hdisj : Disjoint (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K)) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hZξ.2.2.2.2
    have hsd_pos : (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card ≠ 0 := by
      rw [symmDiff_eq_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj]; omega
    rw [sub_self, zero_pow hsd_pos, mul_zero]
  have hPL_1 : c_data ^ C.halfDist ≤ PL_term C P K c_data 1 := by
    unfold PL_term
    rw [one_mul]
    have hr0 : roundSupp ZL 0 = P.S₂ := by ext q; simp [roundSupp, ZL]
    have hrL : roundSupp ZL (Fin.last K) = P.S₂ := by ext q; simp [roundSupp, ZL]
    have hterm_eq : c_data ^ P.R.card * (1 - (1 : ℝ)) ^
        (symmDiff (roundSupp ZL 0) (roundSupp ZL (Fin.last K))).card = c_data ^ C.halfDist := by
      rw [P.card_R, hr0, hrL, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, pow_zero, mul_one]
    rw [← hterm_eq]
    exact Finset.single_le_sum
      (f := fun Zξ => c_data ^ Zξ.2.card * (1 - (1 : ℝ)) ^
        (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card)
      (fun _ _ => mul_nonneg (pow_nonneg (le_of_lt hc) _) (pow_nonneg (by norm_num) _)) hZL_mem
  have hF0 : termLimitingMargin C P K c_data 0 < 0 := by
    unfold termLimitingMargin; rw [hPL_0]; linarith [pow_pos hc C.halfDist]
  have hF1 : 0 < termLimitingMargin C P K c_data 1 := by
    unfold termLimitingMargin; rw [hP0_1]; linarith [pow_pos hc C.halfDist]
  have hcont : Continuous (termLimitingMargin C P K c_data) := by
    unfold termLimitingMargin PL_term P0_term
    exact (continuous_id.mul (continuous_finsetSum _ fun _ _ => by fun_prop)).sub
      (continuous_finsetSum _ fun _ _ => by fun_prop)
  have hnhds : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < termLimitingMargin C P K c_data v :=
    hcont.continuousAt.eventually (lt_mem_nhds hF1)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  let v0 : ℝ := max (1 / 2) (1 - δ / 2)
  refine ⟨hP0_0, hPL_0, hP0_1, hPL_1, hF0, hF1, v0, ⟨?_, ?_⟩, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  · exact max_lt (by norm_num) (by linarith)
  · intro v hv
    apply hδ
    rw [Real.dist_eq, abs_of_neg (by linarith [hv.2])]
    have : 1 - δ / 2 < v := lt_of_le_of_lt (le_max_right _ _) hv.1
    linarith

/-! ### 5. Uniform leading-order convergence & terminal Bayes-risk upper bound -/

/-- Rescaled terminal-readout witness mass `p^{-(m+1)} W_{q, q_data}(σ̃_term*, ℓ)`. -/
noncomputable def rescaledNoisyTermWitness (K : ℕ) (p v q q_data : ℝ) (ℓ : C.LogicalClass) : ℝ :=
  noisyTermJointMass C P K p v q q_data (termWitnessRecord C P K) ℓ / p ^ (C.halfDist + 1)

set_option maxHeartbeats 800000 in
/-- **Theorem S7, Step 5 — Uniform leading-order convergence on `σ̃_term*`**:
along any `(p_j, q_j) → (0⁺, 0⁺)` with `q_j^K / p_j → 0` and `q_data = c_data * p_j` (`c_data > 0`),
`p_j^{-(m+1)} W_{q_j, c_data p_j}(σ̃_term*, ℓ)` converges uniformly over `v ∈ [0, 1]` to
`P_0^term(v; c_data)` (`ℓ = 0`), `P_L^term(v; c_data)` (`ℓ = ℓ(Lbar)`), and `0` (`ℓ ∉ {0, ℓ(Lbar)}`). -/
theorem term_witness_leading_limit {K : ℕ} (hK : 2 ≤ K)
    {p q : ℕ → ℝ} {c_data : ℝ} (hc_pos : 0 < c_data)
    (hp_pos : ∀ᶠ j in atTop, 0 < p j)
    (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j)
    (hq_zero : Tendsto q atTop (𝓝 0))
    (hqK_o_p : Tendsto (fun j => q j ^ K / p j) atTop (𝓝 0))
    (ℓ : C.LogicalClass) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |rescaledNoisyTermWitness C P K (p j) v (q j) (c_data * p j) ℓ -
        (if ℓ = C.zeroClass then P0_term C P K c_data v
         else if ℓ = C.barLClass then PL_term C P K c_data v else 0)| < ε := by
  classical
  intro ε hε
  let yT := termWitnessRecord C P K
  let T_all : Finset ((Fin n → Fin (K + 1) → Bool) × Finset (Fin n)) :=
    Finset.univ.filter fun Zξ =>
      C.syndrome (effTerminalErr Zξ.1 Zξ.2) = C.syndrome P.R ∧
      effTrajClass C (P.S₁ ∪ P.S₂) Zξ.1 Zξ.2 = some ℓ
  have hT_all_eq :
      (Finset.univ.filter fun Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n) =>
        C.syndrome (effTerminalErr Zξ.1 Zξ.2) = yT (Fin.last K) ∧
        effTrajClass C (noisyRefCorr C P K yT) Zξ.1 Zξ.2 = some ℓ) = T_all := by
    ext Zξ; simp [T_all, yT, termWitnessRecord_last, noisyRefCorr_termWitness]
  let S_lead := T_all.filter fun Zξ =>
    isCSSDeadTimeTraj Zξ.1 ∧ trajWeight Zξ.1 + Zξ.2.card = C.halfDist + 1 ∧
    interFlipCount (effCumSyndromeRecord C Zξ.1 Zξ.2) yT = 0
  let S_rem := T_all.filter fun Zξ =>
    ¬(isCSSDeadTimeTraj Zξ.1 ∧ trajWeight Zξ.1 + Zξ.2.card = C.halfDist + 1 ∧
      interFlipCount (effCumSyndromeRecord C Zξ.1 Zξ.2) yT = 0)
  -- Identify `S_lead` with `termLeadZeroSet` (`ℓ = 0`), `termLeadBarLSet` (`ℓ = barLClass`), or `∅`
  have hS_lead_eq : S_lead =
      if ℓ = C.zeroClass then termLeadZeroSet C P K
      else if ℓ = C.barLClass then termLeadBarLSet C P K else ∅ := by
    by_cases h0 : ℓ = C.zeroClass
    · subst h0; simp only [↓reduceIte]
      ext Zξ
      simp only [S_lead, T_all, termLeadZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hsyn, hcls⟩, hadm, hw, hfl⟩
        refine ⟨hadm, hw, hsyn, hfl, ?_⟩
        have hsep := term_lead_class_separation C P hK hadm hw hsyn hfl
        rcases hsep.2 with ⟨hemp, _, _⟩ | ⟨_, hbar⟩
        · exact hemp
        · rw [noisyRefCorr_termWitness] at hbar
          exact absurd (Option.some.inj (hbar.symm.trans hcls)) C.barLClass_ne_zeroClass
      · rintro ⟨hadm, hw, hsyn, hfl, hemp⟩
        have hsep := term_lead_class_separation C P hK hadm hw hsyn hfl
        have hcls : effTrajClass C (P.S₁ ∪ P.S₂) Zξ.1 Zξ.2 = some C.zeroClass := by
          rcases hsep.2 with ⟨_, _, hz⟩ | ⟨h1, _⟩
          · rwa [noisyRefCorr_termWitness] at hz
          · rw [hemp, Finset.card_empty] at h1; omega
        exact ⟨⟨hsyn, hcls⟩, hadm, hw, hfl⟩
    · by_cases hb : ℓ = C.barLClass
      · subst hb; simp only [h0, ↓reduceIte]
        ext Zξ
        simp only [S_lead, T_all, termLeadBarLSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hsyn, hcls⟩, hadm, hw, hfl⟩
          refine ⟨hadm, hw, hsyn, hfl, ?_⟩
          have hsep := term_lead_class_separation C P hK hadm hw hsyn hfl
          rcases hsep.2 with ⟨_, _, hz⟩ | ⟨h1, _⟩
          · rw [noisyRefCorr_termWitness] at hz
            exact absurd (Option.some.inj (hcls.symm.trans hz)) C.barLClass_ne_zeroClass
          · exact h1
        · rintro ⟨hadm, hw, hsyn, hfl, h1⟩
          have hsep := term_lead_class_separation C P hK hadm hw hsyn hfl
          have hcls : effTrajClass C (P.S₁ ∪ P.S₂) Zξ.1 Zξ.2 = some C.barLClass := by
            rcases hsep.2 with ⟨hemp, _, _⟩ | ⟨_, hbar⟩
            · rw [hemp, Finset.card_empty] at h1; omega
            · rwa [noisyRefCorr_termWitness] at hbar
          exact ⟨⟨hsyn, hcls⟩, hadm, hw, hfl⟩
      · simp only [h0, hb, ↓reduceIte]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Zξ hZξ
        simp only [S_lead, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZξ
        rcases hZξ with ⟨⟨hsyn, hcls⟩, hadm, hw, hfl⟩
        have hsep := term_lead_class_separation C P hK hadm hw hsyn hfl
        rcases hsep.2 with ⟨_, _, hz⟩ | ⟨_, hbar⟩
        · rw [noisyRefCorr_termWitness] at hz; exact h0 (Option.some.inj (hcls.symm.trans hz))
        · rw [noisyRefCorr_termWitness] at hbar; exact hb (Option.some.inj (hcls.symm.trans hbar))
  -- Bound for every `Zξ ∈ S_lead`: term equals `factor * leadTerm` with `factor ∈ [low_j, 1]`
  have hlead_term_eq : ∀ {p' v' q' : ℝ}, 0 < p' →
      ∀ Zξ ∈ S_lead,
      (multiWordProb p' (cssDeadTimeRet K v') Zξ.1 * termReadoutProb (c_data * p') Zξ.2 *
        noisyReadoutProb q' (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p' ^ (C.halfDist + 1) =
      (1 - ((K : ℝ) + 1) * p' + p' * v') ^ (n - trajWeight Zξ.1) *
        (1 - c_data * p') ^ (n - Zξ.2.card) * (1 - q') ^ (K * r) *
        (c_data ^ Zξ.2.card * (1 - v') ^ (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card *
          v' ^ (roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K)).card) := by
    intro p' v' q' hp'0 Zξ hZξ
    simp only [S_lead, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZξ
    rcases hZξ with ⟨⟨hsyn, _⟩, hadm, hw, hfl⟩
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p' v' hadm
    unfold termReadoutProb noisyReadoutProb
    rw [hex, if_pos (by dsimp only [yT]; rw [effCumSyndromeRecord_last, termWitnessRecord_last, hsyn]), hfl,
      pow_zero, one_mul, Nat.sub_zero, mul_pow]
    have hpow : p' ^ ((roundSupp Zξ.1 0 ∪ roundSupp Zξ.1 (Fin.last K)).card +
        ∑ t ∈ interiorRounds K, (roundSupp Zξ.1 t).card) * p' ^ Zξ.2.card = p' ^ (C.halfDist + 1) := by
      rw [← pow_add]; exact congrArg (p' ^ ·) hw
    have hpm1_ne : p' ^ (C.halfDist + 1) ≠ 0 := ne_of_gt (pow_pos hp'0 _)
    have htr : (roundSupp Zξ.1 0 ∪ roundSupp Zξ.1 (Fin.last K)).card +
        ∑ t ∈ interiorRounds K, (roundSupp Zξ.1 t).card = trajWeight Zξ.1 := rfl
    rw [← hpow]
    field_simp [ne_of_gt hp'0]
    rw [htr]
    ring
  -- Remainder bound: every `Zξ ∈ S_rem` contributes `≤ max(1, c_data)^n * (p + q + q^K/p)`
  let C_data : ℝ := (max 1 c_data) ^ n
  have hC_data_pos : 0 < C_data := by dsimp only [C_data]; positivity
  have hS_rem_le : ∀ {p' v' q' : ℝ}, 0 < p' → ((K : ℝ) + 1) * p' ≤ 1 → c_data * p' ≤ 1 →
      0 ≤ v' → v' ≤ 1 → 0 ≤ q' → q' ≤ 1 →
      (∑ Zξ ∈ S_rem, multiWordProb p' (cssDeadTimeRet K v') Zξ.1 * termReadoutProb (c_data * p') Zξ.2 *
        noisyReadoutProb q' (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p' ^ (C.halfDist + 1) ≤
      (S_rem.card : ℝ) * C_data * (p' + q' + q' ^ K / p') := by
    intro p' v' q' hp'0 hp'K hcd1 hv'0 hv'1 hq'0 hq'1
    have hpm1_pos : 0 < p' ^ (C.halfDist + 1) := pow_pos hp'0 _
    have hp_le1 : p' ≤ 1 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
      nlinarith only [hp'0, hp'K, hK1]
    rw [Finset.sum_div]
    calc ∑ Zξ ∈ S_rem, (multiWordProb p' (cssDeadTimeRet K v') Zξ.1 * termReadoutProb (c_data * p') Zξ.2 *
          noisyReadoutProb q' (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p' ^ (C.halfDist + 1)
        ≤ ∑ _Zξ ∈ S_rem, C_data * (p' + q' + q' ^ K / p') := by
          refine Finset.sum_le_sum fun Zξ hZξ => ?_
          simp only [S_rem, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZξ
          rcases hZξ with ⟨⟨hsyn, _⟩, hnot⟩
          by_cases hadm : isCSSDeadTimeTraj Zξ.1
          · have hge_m : C.halfDist ≤ trajWeight Zξ.1 + Zξ.2.card := by
              have h1 := card_ge_halfDist_of_syndrome_R C P hsyn
              have h2 := card_symmDiff_le_add (terminalErr Zξ.1) Zξ.2
              have h3 := card_terminalErr_le_trajWeight hK hadm
              unfold effTerminalErr at h1; omega
            have hmw := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zξ.1
            have htr := termReadoutProb_le_pow (mul_nonneg (le_of_lt hc_pos) (le_of_lt hp'0)) hcd1 Zξ.2
            have hcd_le : c_data ^ Zξ.2.card ≤ C_data := by
              have hle_n : Zξ.2.card ≤ n := by simpa using Finset.card_le_univ Zξ.2
              calc c_data ^ Zξ.2.card ≤ (max 1 c_data) ^ Zξ.2.card :=
                    pow_le_pow_left₀ (le_of_lt hc_pos) (le_max_right _ _) _
                _ ≤ (max 1 c_data) ^ n := pow_le_pow_right₀ (le_max_left _ _) hle_n
            have hprod_le : multiWordProb p' (cssDeadTimeRet K v') Zξ.1 * termReadoutProb (c_data * p') Zξ.2 ≤
                C_data * p' ^ (trajWeight Zξ.1 + Zξ.2.card) := by
              have h1 := mul_le_mul hmw htr
                (termReadoutProb_nonneg (mul_nonneg (le_of_lt hc_pos) (le_of_lt hp'0)) hcd1 Zξ.2)
                (pow_nonneg (le_of_lt hp'0) _)
              rw [mul_pow, ← mul_assoc, mul_comm (p' ^ trajWeight Zξ.1), mul_assoc, ← pow_add] at h1
              exact le_trans h1 (mul_le_mul_of_nonneg_right hcd_le (pow_nonneg (le_of_lt hp'0) _))
            have hro_nn := noisyReadoutProb_nonneg hq'0 hq'1 (effCumSyndromeRecord C Zξ.1 Zξ.2) yT
            have hro1 := noisyReadoutProb_le_one hq'0 hq'1 (effCumSyndromeRecord C Zξ.1 Zξ.2) yT
            rcases lt_or_eq_of_le hge_m with hgt_m | heq_m
            · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hgt_m) with hge_m2 | heq_m1
              · -- `|U| + |ξ| ≥ m + 2` ⇒ `≤ C_data * p'`
                have hpw := pow_le_pow_of_le_one (le_of_lt hp'0) hp_le1 hge_m2
                have hnum : multiWordProb p' (cssDeadTimeRet K v') Zξ.1 * termReadoutProb (c_data * p') Zξ.2 *
                    noisyReadoutProb q' (effCumSyndromeRecord C Zξ.1 Zξ.2) yT ≤ C_data * p' ^ (C.halfDist + 2) :=
                  le_trans (mul_le_of_le_one_right (mul_nonneg
                    (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zξ.1)
                    (termReadoutProb_nonneg (mul_nonneg (le_of_lt hc_pos) (le_of_lt hp'0)) hcd1 Zξ.2)) hro1)
                    (le_trans hprod_le (mul_le_mul_of_nonneg_left hpw (le_of_lt hC_data_pos)))
                have hdiv : C_data * p' ^ (C.halfDist + 2) / p' ^ (C.halfDist + 1) = C_data * p' := by
                  rw [pow_succ]; field_simp [ne_of_gt hp'0]
                calc _ ≤ C_data * p' ^ (C.halfDist + 2) / p' ^ (C.halfDist + 1) :=
                      div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                  _ = C_data * p' := hdiv
                  _ ≤ C_data * (p' + q' + q' ^ K / p') := by
                      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_data_pos)
                      have : 0 ≤ q' ^ K / p' := by positivity
                      linarith
              · -- `|U| + |ξ| = m + 1` with `interFlipCount ≥ 1` ⇒ `≤ C_data * q'`
                have hfl_ne : interFlipCount (effCumSyndromeRecord C Zξ.1 Zξ.2) yT ≠ 0 :=
                  fun h => hnot ⟨hadm, heq_m1.symm, h⟩
                have hfl1 : 1 ≤ interFlipCount (effCumSyndromeRecord C Zξ.1 Zξ.2) yT := by omega
                have hro_q : noisyReadoutProb q' (effCumSyndromeRecord C Zξ.1 Zξ.2) yT ≤ q' := by
                  unfold noisyReadoutProb; split_ifs
                  · have h1 := pow_le_pow_of_le_one hq'0 hq'1 hfl1; rw [pow_one] at h1
                    exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _)
                      (pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith))) h1
                  · exact hq'0
                rw [← heq_m1] at hprod_le
                have hnum : multiWordProb p' (cssDeadTimeRet K v') Zξ.1 * termReadoutProb (c_data * p') Zξ.2 *
                    noisyReadoutProb q' (effCumSyndromeRecord C Zξ.1 Zξ.2) yT ≤
                    C_data * p' ^ (C.halfDist + 1) * q' :=
                  mul_le_mul hprod_le hro_q hro_nn (by positivity)
                have hdiv : C_data * p' ^ (C.halfDist + 1) * q' / p' ^ (C.halfDist + 1) = C_data * q' := by
                  field_simp [ne_of_gt hpm1_pos]
                calc _ ≤ C_data * p' ^ (C.halfDist + 1) * q' / p' ^ (C.halfDist + 1) :=
                      div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                  _ = C_data * q' := hdiv
                  _ ≤ C_data * (p' + q' + q' ^ K / p') := by
                      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_data_pos)
                      have : 0 ≤ q' ^ K / p' := by positivity
                      linarith
            · -- `|U| + |ξ| = m` ⇒ `interFlipCount ≥ K` ⇒ `≤ C_data * (q'^K / p')`
              have hflK := term_weightM_interFlipCount_ge C P hK hadm heq_m.symm hsyn
              have hro_qK : noisyReadoutProb q' (effCumSyndromeRecord C Zξ.1 Zξ.2) yT ≤ q' ^ K := by
                unfold noisyReadoutProb; split_ifs
                · have h1 := pow_le_pow_of_le_one hq'0 hq'1 hflK
                  exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _)
                    (pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith))) h1
                · positivity
              rw [← heq_m] at hprod_le
              have hnum : multiWordProb p' (cssDeadTimeRet K v') Zξ.1 * termReadoutProb (c_data * p') Zξ.2 *
                  noisyReadoutProb q' (effCumSyndromeRecord C Zξ.1 Zξ.2) yT ≤
                  C_data * p' ^ C.halfDist * q' ^ K :=
                mul_le_mul hprod_le hro_qK hro_nn (by positivity)
              have hdiv : C_data * p' ^ C.halfDist * q' ^ K / p' ^ (C.halfDist + 1) =
                  C_data * (q' ^ K / p') := by
                rw [pow_succ]; field_simp [ne_of_gt hp'0]
              calc _ ≤ C_data * p' ^ C.halfDist * q' ^ K / p' ^ (C.halfDist + 1) :=
                    div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                _ = C_data * (q' ^ K / p') := hdiv
                _ ≤ C_data * (p' + q' + q' ^ K / p') := by
                    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_data_pos); linarith
          · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p' v' hadm, zero_mul, zero_mul, zero_div]
            positivity
      _ = (S_rem.card : ℝ) * C_data * (p' + q' + q' ^ K / p') := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Combine uniform factor convergence on `S_lead` and vanishing remainder on `S_rem`
  have hfac_tend : Tendsto (fun j =>
      (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n * (1 - q j) ^ (K * r))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun j => (1 - ((K : ℝ) + 1) * p j) ^ n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ((K : ℝ) + 1))).mul hp_zero)).pow n
    have h2 : Tendsto (fun j => (1 - c_data * p j) ^ n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := c_data)).mul hp_zero)).pow n
    have h3 : Tendsto (fun j => (1 - q j) ^ (K * r)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).pow (K * r)
    simpa using (h1.mul h2).mul h3
  have hfac_err : ∀ᶠ j in atTop,
      (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n * (1 - q j) ^ (K * r)) *
        ((S_lead.card : ℝ) * C_data + 1) < ε / 2 := by
    have ht : Tendsto (fun j =>
        (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n * (1 - q j) ^ (K * r)) *
          ((S_lead.card : ℝ) * C_data + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hfac_tend).mul
        (tendsto_const_nhds (x := (S_lead.card : ℝ) * C_data + 1))
    exact (tendsto_order.mp ht).2 (ε / 2) (by positivity)
  have hrem_small : ∀ᶠ j in atTop,
      (S_rem.card : ℝ) * C_data * (p j + q j + q j ^ K / p j) < ε / 2 := by
    have ht : Tendsto (fun j => (S_rem.card : ℝ) * C_data * (p j + q j + q j ^ K / p j)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (S_rem.card : ℝ) * C_data)).mul ((hp_zero.add hq_zero).add hqK_o_p)
    exact (tendsto_order.mp ht).2 (ε / 2) (by positivity)
  have hp_sm : ∀ᶠ j in atTop, ((K : ℝ) + 1) * p j ≤ 1 ∧ c_data * p j ≤ 1 := by
    have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
    have h2 : ∀ᶠ j in atTop, p j < 1 / c_data := (tendsto_order.mp hp_zero).2 _ (by positivity)
    filter_upwards [h1, h2] with j hj1 hj2
    have h1' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj1
    have h2' := (lt_div_iff₀ hc_pos).mp hj2
    exact ⟨by linarith, by linarith⟩
  have hq_le1 : ∀ᶠ j in atTop, q j ≤ 1 :=
    ((tendsto_order.mp hq_zero).2 1 (by norm_num)).mono fun _ h => le_of_lt h
  filter_upwards [hp_pos, hp_sm, hq_nn, hq_le1, hfac_err, hrem_small]
    with j hpj ⟨hpjK, hcd1⟩ hqj0 hqj1 hfe hre
  intro v hv
  have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
  let leadVal : ℝ :=
    if ℓ = C.zeroClass then P0_term C P K c_data v
    else if ℓ = C.barLClass then PL_term C P K c_data v else 0
  have hlead_sum : leadVal =
      ∑ Zξ ∈ S_lead,
        c_data ^ Zξ.2.card * (1 - v) ^ (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card *
          v ^ (roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K)).card := by
    dsimp only [leadVal]
    rw [hS_lead_eq]
    by_cases h0 : ℓ = C.zeroClass
    · simp only [if_pos h0]; unfold P0_term
      refine Finset.sum_congr rfl fun Zξ hZξ => ?_
      have hemp : roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K) = ∅ :=
        (Finset.mem_filter.mp hZξ).2.2.2.2.2
      rw [hemp, Finset.card_empty, pow_zero, mul_one]
    · by_cases hb : ℓ = C.barLClass
      · simp only [if_neg h0, if_pos hb]; unfold PL_term
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Zξ hZξ => ?_
        have h1 : (roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K)).card = 1 :=
          (Finset.mem_filter.mp hZξ).2.2.2.2.2
        rw [h1, pow_one]; ring
      · simp [h0, hb]
  have hsplit : rescaledNoisyTermWitness C P K (p j) v (q j) (c_data * p j) ℓ =
      (∑ Zξ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) +
      (∑ Zξ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) := by
    unfold rescaledNoisyTermWitness noisyTermJointMass
    rw [hT_all_eq, ← add_div]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not T_all _ _).symm
  -- Bound `|(S_lead sum) / p^{m+1} - leadVal| < ε / 2`
  have hlead_err :
      |(∑ Zξ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) - leadVal| < ε / 2 := by
    rw [Finset.sum_div, hlead_sum, ← Finset.sum_sub_distrib]
    have hlow_le : ∀ Zξ ∈ S_lead,
        (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n * (1 - q j) ^ (K * r) ≤
        (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zξ.1) *
          (1 - c_data * p j) ^ (n - Zξ.2.card) * (1 - q j) ^ (K * r) ∧
        (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zξ.1) *
          (1 - c_data * p j) ^ (n - Zξ.2.card) * (1 - q j) ^ (K * r) ≤ 1 := by
      intro Zξ _
      have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p j := by linarith only [hpjK]
      have hpj_v_nn : 0 ≤ p j * v := mul_nonneg (le_of_lt hpj) hv.1
      have ha0v : 0 ≤ 1 - ((K : ℝ) + 1) * p j + p j * v := by linarith only [ha0, hpj_v_nn]
      have ha1 : 1 - ((K : ℝ) + 1) * p j + p j * v ≤ 1 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
        have hpv : p j * v ≤ p j := mul_le_of_le_one_right (le_of_lt hpj) hv.2
        have hKp : p j ≤ ((K : ℝ) + 1) * p j := by nlinarith only [hpj, hK1]
        linarith only [hpv, hKp]
      have h1 : (1 - ((K : ℝ) + 1) * p j) ^ n ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zξ.1) :=
        le_trans (pow_le_pow_of_le_one ha0 (by
            have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
            have : 0 ≤ ((K : ℝ) + 1) * p j := mul_nonneg hK0 (le_of_lt hpj)
            linarith only [this]) (Nat.sub_le n _))
          (pow_le_pow_left₀ ha0 (by linarith only [hpj_v_nn]) _)
      have hcd_nn : 0 ≤ c_data * p j := mul_nonneg (le_of_lt hc_pos) (le_of_lt hpj)
      have hcd0 : 0 ≤ 1 - c_data * p j := by linarith only [hcd1]
      have h2 : (1 - c_data * p j) ^ n ≤ (1 - c_data * p j) ^ (n - Zξ.2.card) :=
        pow_le_pow_of_le_one hcd0 (by linarith only [hcd_nn]) (Nat.sub_le n _)
      constructor
      · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hqj1) _)
        exact mul_le_mul h1 h2 (pow_nonneg hcd0 _) (pow_nonneg ha0v _)
      · have hb1 : (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zξ.1) ≤ 1 :=
          pow_le_one₀ ha0v ha1
        have hb2 : (1 - c_data * p j) ^ (n - Zξ.2.card) ≤ 1 :=
          pow_le_one₀ hcd0 (by linarith only [hcd_nn])
        have hb3 : (1 - q j) ^ (K * r) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith only [hqj0])
        have hb12 : (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zξ.1) *
            (1 - c_data * p j) ^ (n - Zξ.2.card) ≤ 1 :=
          le_trans (mul_le_of_le_one_right (pow_nonneg ha0v _) hb2) hb1
        exact le_trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha0v _) (pow_nonneg hcd0 _)) hb3) hb12
    calc |∑ Zξ ∈ S_lead, ((multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
            noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) -
            c_data ^ Zξ.2.card * (1 - v) ^ (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card *
              v ^ (roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K)).card)|
        ≤ ∑ Zξ ∈ S_lead, |(multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
            noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) -
            c_data ^ Zξ.2.card * (1 - v) ^ (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card *
              v ^ (roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K)).card| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Zξ ∈ S_lead,
            (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n * (1 - q j) ^ (K * r)) * C_data := by
          refine Finset.sum_le_sum fun Zξ hZξ => ?_
          rw [hlead_term_eq hpj Zξ hZξ]
          set fac := (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - trajWeight Zξ.1) *
            (1 - c_data * p j) ^ (n - Zξ.2.card) * (1 - q j) ^ (K * r)
          set term := c_data ^ Zξ.2.card *
            (1 - v) ^ (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card *
            v ^ (roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K)).card
          have hfac_b := hlow_le Zξ hZξ
          have hterm_nn : 0 ≤ term := by
            have := hv.1; have := hv.2; dsimp only [term]; positivity
          have hterm_le : term ≤ C_data := by
            have hle_n : Zξ.2.card ≤ n := by simpa using Finset.card_le_univ Zξ.2
            have hcd : c_data ^ Zξ.2.card ≤ C_data :=
              le_trans (pow_le_pow_left₀ (le_of_lt hc_pos) (le_max_right _ _) _)
                (pow_le_pow_right₀ (le_max_left _ _) hle_n)
            have h1 : (1 - v) ^ (symmDiff (roundSupp Zξ.1 0) (roundSupp Zξ.1 (Fin.last K))).card ≤ 1 :=
              pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith [hv.1])
            have h2 : v ^ (roundSupp Zξ.1 0 ∩ roundSupp Zξ.1 (Fin.last K)).card ≤ 1 :=
              pow_le_one₀ hv.1 hv.2
            dsimp only [term]
            exact le_trans (mul_le_of_le_one_right (by have := hv.2; positivity) h2)
              (le_trans (mul_le_of_le_one_right (by positivity) h1) hcd)
          have hsub : fac * term - term = (fac - 1) * term := by ring
          rw [hsub, abs_mul, abs_of_nonneg hterm_nn, abs_of_nonpos (by linarith [hfac_b.2])]
          exact mul_le_mul (by linarith [hfac_b.1]) hterm_le hterm_nn (by linarith [hfac_b.1, hfac_b.2])
      _ = (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n * (1 - q j) ^ (K * r)) *
            ((S_lead.card : ℝ) * C_data) := by simp; ring
      _ < ε / 2 := by
          have h1 : 0 ≤ 1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n * (1 - q j) ^ (K * r) := by
            have ha : (1 - ((K : ℝ) + 1) * p j) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by nlinarith)
            have hb : (1 - c_data * p j) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by nlinarith)
            have hc : (1 - q j) ^ (K * r) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith)
            have hab : (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n ≤ 1 :=
              le_trans (mul_le_of_le_one_right (pow_nonneg (by linarith) _) hb) ha
            have habc : (1 - ((K : ℝ) + 1) * p j) ^ n * (1 - c_data * p j) ^ n * (1 - q j) ^ (K * r) ≤ 1 :=
              le_trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) hc) hab
            linarith
          nlinarith
  have hrem_err :
      |(∑ Zξ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1)| < ε / 2 := by
    have hnn : 0 ≤ (∑ Zξ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) :=
      div_nonneg (Finset.sum_nonneg fun Zξ _ =>
        mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK hv.1 hv.2 Zξ.1)
          (termReadoutProb_nonneg (mul_nonneg (le_of_lt hc_pos) (le_of_lt hpj)) hcd1 Zξ.2))
          (noisyReadoutProb_nonneg hqj0 hqj1 _ _)) (le_of_lt hpm1_pos)
    rw [abs_of_nonneg hnn]
    exact lt_of_le_of_lt (hS_rem_le hpj hpjK hcd1 hv.1 hv.2 hqj0 hqj1) hre
  rw [hsplit]
  have hrew :
      (∑ Zξ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) +
      (∑ Zξ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) - leadVal =
      ((∑ Zξ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) - leadVal) +
      (∑ Zξ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
        noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) := by ring
  dsimp only [leadVal] at hrew hlead_err
  rw [hrew]
  linarith [abs_add_le
    ((∑ Zξ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
      noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1) -
      (if ℓ = C.zeroClass then P0_term C P K c_data v
       else if ℓ = C.barLClass then PL_term C P K c_data v else 0))
    ((∑ Zξ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p j) Zξ.2 *
      noisyReadoutProb (q j) (effCumSyndromeRecord C Zξ.1 Zξ.2) yT) / p j ^ (C.halfDist + 1))]

private lemma term_site_union_bound {K : ℕ} (hK : 2 ≤ K) {p v c_data : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hc0 : 0 ≤ c_data) (hcd1 : c_data * p ≤ 1) (S : Finset (Fin n)) :
    ∑ Zξ ∈ Finset.univ.filter (fun Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n) =>
        ∀ i ∈ S, Zξ.1 i ≠ (fun _ => false) ∨ i ∈ Zξ.2),
      multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 ≤
    (((K : ℝ) + 1 + c_data) * p) ^ S.card := by
  have hqd0 : 0 ≤ c_data * p := mul_nonneg hc0 hp0
  let e : (Fin n → (Fin (K + 1) → Bool) × Bool) ≃ (Fin n → Fin (K + 1) → Bool) × Finset (Fin n) :=
    { toFun := fun g => (fun i => (g i).1, Finset.univ.filter fun i => (g i).2 = true)
      invFun := fun Zξ i => (Zξ.1 i, decide (i ∈ Zξ.2))
      left_inv := fun g => by funext i; ext1; rfl; cases h : (g i).2 <;> simp [h]
      right_inv := fun ⟨Z, ξ⟩ => by ext1; rfl; ext i; simp }
  let f : Fin n → ((Fin (K + 1) → Bool) × Bool) → ℝ := fun i zb =>
    let w := wordProb p (cssDeadTimeRet K v) zb.1 * (if zb.2 = true then c_data * p else 1 - c_data * p)
    if i ∈ S then (if zb.1 ≠ (fun _ => false) ∨ zb.2 = true then w else 0) else w
  have hfilt : ∀ g : Fin n → (Fin (K + 1) → Bool) × Bool,
      (if ∀ i ∈ S, (e g).1 i ≠ (fun _ => false) ∨ i ∈ (e g).2 then
        multiWordProb p (cssDeadTimeRet K v) (e g).1 * termReadoutProb (c_data * p) (e g).2
      else 0) = ∏ i : Fin n, f i (g i) := by
    intro g
    have htr_prod : termReadoutProb (c_data * p) (e g).2 =
        ∏ i : Fin n, (if (g i).2 = true then c_data * p else 1 - c_data * p) := by
      unfold termReadoutProb
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 2
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => (g i).2 = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      have hcard_e : (e g).2.card = (Finset.univ.filter fun i : Fin n => (g i).2 = true).card := rfl
      rw [hcard_e]; omega
    by_cases hS : ∀ i ∈ S, (e g).1 i ≠ (fun _ => false) ∨ i ∈ (e g).2
    · rw [if_pos hS, htr_prod]; unfold multiWordProb; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [f]
      by_cases hi : i ∈ S
      · have hcond : (g i).1 ≠ (fun _ => false) ∨ (g i).2 = true := by simpa [e] using hS i hi
        rw [if_pos hi, if_pos hcond]; rfl
      · rw [if_neg hi]; rfl
    · rw [if_neg hS]
      push Not at hS
      rcases hS with ⟨i, hiS, hiz, hib⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hiz' : (g i).1 = (fun _ => false) := by simpa [e] using hiz
      have hb : (g i).2 ≠ true := by simpa [e] using hib
      dsimp only [f]
      rw [if_pos hiS, if_neg (by rintro (h | h); exact h hiz'; exact hb h)]
  rw [Finset.sum_filter, ← Fintype.sum_equiv e (fun g =>
      if ∀ i ∈ S, (e g).1 i ≠ (fun _ => false) ∨ i ∈ (e g).2 then
        multiWordProb p (cssDeadTimeRet K v) (e g).1 * termReadoutProb (c_data * p) (e g).2
      else 0) _ (fun _ => rfl)]
  simp_rw [hfilt]
  rw [← Fintype.prod_sum]
  have hsite_nn : ∀ i : Fin n, 0 ≤ ∑ zb : (Fin (K + 1) → Bool) × Bool, f i zb := by
    intro i
    refine Finset.sum_nonneg fun zb _ => ?_
    dsimp only [f]
    have hw : 0 ≤ wordProb p (cssDeadTimeRet K v) zb.1 * (if zb.2 = true then c_data * p else 1 - c_data * p) :=
      mul_nonneg (wordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 zb.1) (by split_ifs <;> linarith only [hqd0, hcd1])
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      by_cases hc' : zb.1 ≠ (fun _ => false) ∨ zb.2 = true
      · rw [if_pos hc']; exact hw
      · rw [if_neg hc']
    · rw [if_neg hi]; exact hw
  have hsite_le : ∀ i : Fin n,
      ∑ zb : (Fin (K + 1) → Bool) × Bool, f i zb ≤ if i ∈ S then ((K : ℝ) + 1 + c_data) * p else 1 := by
    intro i
    dsimp only [f]
    have htot_pair : ∑ zb : (Fin (K + 1) → Bool) × Bool,
        wordProb p (cssDeadTimeRet K v) zb.1 * (if zb.2 = true then c_data * p else 1 - c_data * p) = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hbool : (∑ b : Bool, if b = true then c_data * p else 1 - c_data * p) = 1 := by
        have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
        rw [huniv, Finset.sum_pair (by decide)]; simp
      simp_rw [hbool, mul_one]
      exact sum_wordProb p (cssDeadTimeRet K v)
    by_cases hi : i ∈ S
    · simp only [if_pos hi]
      let pt : (Fin (K + 1) → Bool) × Bool := (fun _ => false, false)
      have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset ((Fin (K + 1) → Bool) × Bool)))
        (f := fun zb => wordProb p (cssDeadTimeRet K v) zb.1 *
          (if zb.2 = true then c_data * p else 1 - c_data * p)) (a := pt) (Finset.mem_univ pt)
      have hsum_eq : ∑ zb : (Fin (K + 1) → Bool) × Bool,
          (if zb.1 ≠ (fun _ => false) ∨ zb.2 = true then
            wordProb p (cssDeadTimeRet K v) zb.1 * (if zb.2 = true then c_data * p else 1 - c_data * p)
          else 0) =
          ∑ zb ∈ Finset.univ.erase pt,
            wordProb p (cssDeadTimeRet K v) zb.1 * (if zb.2 = true then c_data * p else 1 - c_data * p) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ⟨z, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, pt,
          ne_eq, Prod.mk.injEq]
        cases b <;> simp
      rw [hsum_eq]
      have hzero : wordProb (T := K + 1) p (cssDeadTimeRet K v) (fun _ => false) = 1 - ((K : ℝ) + 1) * p + p * v := by
        have h := wordProb_deadTime_succ hK p v
          (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v) (fun _ => false)
        have hws : wordSupport (fun _ : Fin (K + 1) => false) = ∅ := by ext t; simp [wordSupport]
        rw [hws, if_pos rfl] at h; exact h
      have hpt : wordProb p (cssDeadTimeRet K v) pt.1 * (if pt.2 = true then c_data * p else 1 - c_data * p) =
          (1 - ((K : ℝ) + 1) * p + p * v) * (1 - c_data * p) := by
        dsimp only [pt]; simp [hzero]
      dsimp only at hsplit
      rw [htot_pair, hpt] at hsplit
      have hid : (1 - ((K : ℝ) + 1) * p + p * v) * (1 - c_data * p) =
          1 - ((K : ℝ) + 1 + c_data) * p + ((K : ℝ) + 1) * p * (c_data * p) + p * v * (1 - c_data * p) := by ring
      have h1 : 0 ≤ p * v * (1 - c_data * p) := mul_nonneg (mul_nonneg hp0 hv0) (sub_nonneg.mpr hcd1)
      have h2 : 0 ≤ ((K : ℝ) + 1) * p * (c_data * p) := mul_nonneg (mul_nonneg (by positivity) hp0) hqd0
      linarith only [hsplit, hid, h1, h2]
    · simp only [if_neg hi]; exact le_of_eq htot_pair
  calc ∏ i : Fin n, ∑ zb : (Fin (K + 1) → Bool) × Bool, f i zb
      ≤ ∏ i : Fin n, (if i ∈ S then ((K : ℝ) + 1 + c_data) * p else 1) :=
        Finset.prod_le_prod (fun i _ => hsite_nn i) (fun i _ => hsite_le i)
    _ = (((K : ℝ) + 1 + c_data) * p) ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        have hf : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
        rw [hf]

set_option maxHeartbeats 800000 in
/-- **Theorem S7, Step 6 — Uniform terminal Bayes-risk upper bound with destructive terminal
data-qubit readout**:
`R_h* ≤ C(n, m + 1) (K + 1 + c_data)^{m+1} p^{m+1}` uniformly for all `q ∈ [0, 1]`. -/
theorem term_bayesRisk_le_union {K : ℕ} (hK : 2 ≤ K) {p v q c_data : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : 0 ≤ c_data) (hcd1 : c_data * p ≤ 1) :
    bayesRisk (noisyTermJointMass C P K p v q (c_data * p)) ≤
      ((Nat.choose n (C.halfDist + 1) : ℝ) * ((K : ℝ) + 1 + c_data) ^ (C.halfDist + 1)) *
        p ^ (C.halfDist + 1) := by
  let δTerm := deterministicDecoder (termMWDecoderFun C P K)
  refine le_trans (bayesRisk_le_risk _ δTerm) ?_
  have hqd0 : 0 ≤ c_data * p := mul_nonneg hc0 hp0
  -- Correctness of `termMWDecoderFun` whenever `(effTerminalErr Z ξ).card ≤ m`
  have hok : ∀ {Z : Fin n → Fin (K + 1) → Bool} {ξ : Finset (Fin n)} {y : Fin (K + 1) → Fin r → Bool},
      C.syndrome (effTerminalErr Z ξ) = y (Fin.last K) → (effTerminalErr Z ξ).card ≤ C.halfDist →
      effTrajClass C (noisyRefCorr C P K y) Z ξ = some (termMWDecoderFun C P K y) := by
    intro Z ξ y hsyn hlow
    have hex : ∃ e : Finset (Fin n), C.syndrome e = y (Fin.last K) ∧ e.card ≤ C.halfDist :=
      ⟨effTerminalErr Z ξ, hsyn, hlow⟩
    have hmw : C.syndrome (mwRoundCorr C (y (Fin.last K))) = y (Fin.last K) ∧
        (mwRoundCorr C (y (Fin.last K))).card ≤ C.halfDist := by
      unfold mwRoundCorr; rw [dif_pos hex]; exact hex.choose_spec
    have hkerZ := noisyRefCorr_syndrome_compat C P hsyn
    have hkerHat := noisyRefCorr_syndrome_compat C P hmw.1
    have hdiff_ker : C.inKer (symmDiff (effTerminalErr Z ξ) (mwRoundCorr C (y (Fin.last K)))) :=
      (C.syndrome_eq_iff_symmDiff_inKer _ _).mp (hsyn.trans hmw.1.symm)
    have hdiff_lt : (symmDiff (effTerminalErr Z ξ) (mwRoundCorr C (y (Fin.last K)))).card < 2 * C.halfDist + 1 := by
      have hle := card_symmDiff_le_add (effTerminalErr Z ξ) (mwRoundCorr C (y (Fin.last K)))
      omega
    have hdiff_stab : symmDiff (effTerminalErr Z ξ) (mwRoundCorr C (y (Fin.last K))) ∈ C.stabX :=
      C.mem_stabX_of_inKer_of_card_lt hdiff_ker hdiff_lt
    unfold effTrajClass termMWDecoderFun
    rw [dif_pos hkerZ, dif_pos hkerHat]
    congr 1
    rw [C.classOf_eq_iff, symmDiff_cancel_right_both]
    exact hdiff_stab
  -- Sum out `y` using `sum_noisyReadoutProb_eq_one` (keeping `Finset.univ` sums to avoid `Finset.filter` unification overhead!)
  have hrisk_le : risk (noisyTermJointMass C P K p v q (c_data * p)) δTerm ≤
      ∑ Zξ ∈ Finset.univ.filter (fun Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n) =>
          C.halfDist + 1 ≤ (effTerminalErr Zξ.1 Zξ.2).card),
        multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 := by
    unfold risk noisyTermJointMass δTerm deterministicDecoder
    rw [Finset.sum_filter]
    have hinner : ∀ y : Fin (K + 1) → Fin r → Bool,
        ∑ ℓ : C.LogicalClass,
          (∑ Zξ ∈ Finset.univ.filter (fun Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n) =>
              C.syndrome (effTerminalErr Zξ.1 Zξ.2) = y (Fin.last K) ∧
              effTrajClass C (noisyRefCorr C P K y) Zξ.1 Zξ.2 = some ℓ),
            multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 *
              noisyReadoutProb q (effCumSyndromeRecord C Zξ.1 Zξ.2) y) *
          (1 - if ℓ = termMWDecoderFun C P K y then (1 : ℝ) else 0) ≤
        ∑ Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n),
          if C.halfDist + 1 ≤ (effTerminalErr Zξ.1 Zξ.2).card then
            multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 *
              noisyReadoutProb q (effCumSyndromeRecord C Zξ.1 Zξ.2) y
          else 0 := by
      intro y
      simp_rw [Finset.sum_filter, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun Zξ _ => ?_
      have hw_nn : 0 ≤ multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 *
          noisyReadoutProb q (effCumSyndromeRecord C Zξ.1 Zξ.2) y :=
        mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Zξ.1)
          (termReadoutProb_nonneg hqd0 hcd1 Zξ.2)) (noisyReadoutProb_nonneg hq0 hq1 _ _)
      by_cases hsyn : C.syndrome (effTerminalErr Zξ.1 Zξ.2) = y (Fin.last K)
      · cases hcls : effTrajClass C (noisyRefCorr C P K y) Zξ.1 Zξ.2 with
        | none =>
          rw [Finset.sum_eq_zero fun ℓ _ => by simp]
          split_ifs <;> linarith only [hw_nn]
        | some ℓ₀ =>
          rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ ℓ₀) h)]
          rw [if_pos ⟨hsyn, rfl⟩]
          by_cases hhi : C.halfDist + 1 ≤ (effTerminalErr Zξ.1 Zξ.2).card
          · rw [if_pos hhi]; split_ifs <;> linarith only [hw_nn]
          · rw [if_neg hhi]
            have heq := Option.some.inj (hcls.symm.trans (hok hsyn (by omega)))
            simp [heq]
      · rw [Finset.sum_eq_zero fun ℓ _ => by simp [hsyn]]
        split_ifs <;> linarith only [hw_nn]
    calc _ ≤ ∑ y : Fin (K + 1) → Fin r → Bool,
            ∑ Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n),
              if C.halfDist + 1 ≤ (effTerminalErr Zξ.1 Zξ.2).card then
                multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 *
                  noisyReadoutProb q (effCumSyndromeRecord C Zξ.1 Zξ.2) y
              else 0 := Finset.sum_le_sum fun y _ => hinner y
      _ = ∑ Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n),
            ∑ y : Fin (K + 1) → Fin r → Bool,
              if C.halfDist + 1 ≤ (effTerminalErr Zξ.1 Zξ.2).card then
                multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 *
                  noisyReadoutProb q (effCumSyndromeRecord C Zξ.1 Zξ.2) y
              else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun Zξ _ => ?_
          by_cases hhi : C.halfDist + 1 ≤ (effTerminalErr Zξ.1 Zξ.2).card
          · simp only [if_pos hhi, ← Finset.mul_sum, sum_noisyReadoutProb_eq_one, mul_one]
          · simp only [if_neg hhi, Finset.sum_const_zero]
  -- Cover `{(effTerminalErr Z ξ).card ≥ m + 1}` using `Finset.univ` sums directly (zero `biUnion` overhead!)
  have hcover_sum :
      (∑ Zξ ∈ Finset.univ.filter (fun Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n) =>
          C.halfDist + 1 ≤ (effTerminalErr Zξ.1 Zξ.2).card),
        multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1),
        ∑ Zξ ∈ Finset.univ.filter (fun Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n) =>
            ∀ i ∈ S, Zξ.1 i ≠ (fun _ => false) ∨ i ∈ Zξ.2),
          multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun Zξ _ => ?_
    have hw_nn : 0 ≤ multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 :=
      mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Zξ.1)
        (termReadoutProb_nonneg hqd0 hcd1 Zξ.2)
    by_cases hhi : C.halfDist + 1 ≤ (effTerminalErr Zξ.1 Zξ.2).card
    · rw [if_pos hhi]
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hhi
      have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
      have hScond : ∀ i ∈ S, Zξ.1 i ≠ (fun _ => false) ∨ i ∈ Zξ.2 := by
        intro i hiS
        have hiE : i ∈ effTerminalErr Zξ.1 Zξ.2 := hSsub hiS
        unfold effTerminalErr at hiE
        rcases Finset.mem_symmDiff.mp hiE with ⟨hiT, _⟩ | ⟨hiξ, _⟩
        · left; intro hzero
          simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
            roundSupp, hzero] at hiT
          simp at hiT
        · right; exact hiξ
      refine le_trans (by rw [if_pos hScond] : multiWordProb p (cssDeadTimeRet K v) Zξ.1 *
          termReadoutProb (c_data * p) Zξ.2 ≤ if ∀ i ∈ S, Zξ.1 i ≠ (fun _ => false) ∨ i ∈ Zξ.2 then
            multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 else 0) ?_
      exact Finset.single_le_sum (f := fun S' => if ∀ i ∈ S', Zξ.1 i ≠ (fun _ => false) ∨ i ∈ Zξ.2 then
          multiWordProb p (cssDeadTimeRet K v) Zξ.1 * termReadoutProb (c_data * p) Zξ.2 else 0)
        (fun S' _ => by dsimp only; split_ifs <;> linarith only [hw_nn]) hSmem
    · rw [if_neg hhi]
      exact Finset.sum_nonneg fun S' _ => by split_ifs <;> linarith only [hw_nn]
  calc risk (noisyTermJointMass C P K p v q (c_data * p)) δTerm
      ≤ _ := hrisk_le
    _ ≤ _ := hcover_sum
    _ ≤ ∑ _S ∈ Finset.univ.powersetCard (C.halfDist + 1),
          (((K : ℝ) + 1 + c_data) * p) ^ (C.halfDist + 1) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [← (Finset.mem_powersetCard.mp hS).2]
        exact term_site_union_bound hK hp0 hpK hv0 hv1 hc0 hcd1 S
    _ = ((Nat.choose n (C.halfDist + 1) : ℝ) * ((K : ℝ) + 1 + c_data) ^ (C.halfDist + 1)) *
          p ^ (C.halfDist + 1) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_pow]
        ring

private lemma term_bayesRisk_pos {K : ℕ} (hK : 2 ≤ K) {p v q c_data : ℝ}
    (hc_pos : 0 < c_data) (hp0 : 0 < p) (hpK : ((K : ℝ) + 1) * p ≤ 1)
    (hv0 : 0 < v) (hv1 : v < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcd1 : c_data * p < 1) :
    0 < bayesRisk (noisyTermJointMass C P K p v q (c_data * p)) := by
  have hbd := term_boundary_signs C P hK hc_pos
  have hZ0_nonempty : (termLeadZeroSet C P K).Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h0 : P0_term C P K c_data 0 = 0 := by unfold P0_term; rw [hem, Finset.sum_empty]
    linarith [hbd.1, pow_pos hc_pos C.halfDist]
  have hZL_nonempty : (termLeadBarLSet C P K).Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h0 : PL_term C P K c_data 1 = 0 := by unfold PL_term; rw [hem, Finset.sum_empty, mul_zero]
    linarith [hbd.2.2.2.1, pow_pos hc_pos C.halfDist]
  obtain ⟨Zξ0, hZξ0⟩ := hZ0_nonempty
  obtain ⟨ZξL, hZξL⟩ := hZL_nonempty
  have h1mv_pos : 0 < 1 - v := sub_pos.mpr hv1
  have ha_pos' : 0 < 1 - ((K : ℝ) + 1) * p + p * v := by
    have : 0 < p * v := mul_pos hp0 hv0
    linarith only [hpK, this]
  have hpos_of_lead : ∀ {Zξ : (Fin n → Fin (K + 1) → Bool) × Finset (Fin n)} {ℓ : C.LogicalClass},
      isCSSDeadTimeTraj Zξ.1 → C.syndrome (effTerminalErr Zξ.1 Zξ.2) = C.syndrome P.R →
      interFlipCount (effCumSyndromeRecord C Zξ.1 Zξ.2) (termWitnessRecord C P K) = 0 →
      effTrajClass C (noisyRefCorr C P K (termWitnessRecord C P K)) Zξ.1 Zξ.2 = some ℓ →
      0 < noisyTermJointMass C P K p v q (c_data * p) (termWitnessRecord C P K) ℓ := by
    intro Zξ ℓ hadm hsyn hfl hcls
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p v hadm
    have hmp : 0 < multiWordProb p (cssDeadTimeRet K v) Zξ.1 := by rw [hex]; positivity
    have htr : 0 < termReadoutProb (c_data * p) Zξ.2 := by
      unfold termReadoutProb; have : 0 < 1 - c_data * p := sub_pos.mpr hcd1; positivity
    have hro : 0 < noisyReadoutProb q (effCumSyndromeRecord C Zξ.1 Zξ.2) (termWitnessRecord C P K) := by
      unfold noisyReadoutProb
      rw [if_pos (by rw [effCumSyndromeRecord_last, termWitnessRecord_last, hsyn]), hfl, pow_zero, one_mul]
      exact pow_pos (sub_pos.mpr hq1) _
    unfold noisyTermJointMass
    rw [Finset.sum_filter]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (s := Finset.univ) (a := Zξ) ?_ (Finset.mem_univ Zξ))
    · rw [if_pos ⟨by rw [termWitnessRecord_last]; exact hsyn, hcls⟩]
      exact mul_pos (mul_pos hmp htr) hro
    · intro Zξ' _
      split_ifs
      · exact mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp0) hpK (le_of_lt hv0) (le_of_lt hv1) Zξ'.1)
          (termReadoutProb_nonneg (mul_nonneg (le_of_lt hc_pos) (le_of_lt hp0)) (le_of_lt hcd1) Zξ'.2))
          (noisyReadoutProb_nonneg hq0 (le_of_lt hq1) _ _)
      · exact le_rfl
  have h0_mem := (Finset.mem_filter.mp hZξ0).2
  have hL_mem := (Finset.mem_filter.mp hZξL).2
  have h0_cls : effTrajClass C (noisyRefCorr C P K (termWitnessRecord C P K)) Zξ0.1 Zξ0.2 = some C.zeroClass := by
    rcases (term_lead_class_separation C P hK h0_mem.1 h0_mem.2.1 h0_mem.2.2.1 h0_mem.2.2.2.1).2 with
      ⟨_, _, hz⟩ | ⟨h1, _⟩
    · exact hz
    · rw [h0_mem.2.2.2.2, Finset.card_empty] at h1; omega
  have hL_cls : effTrajClass C (noisyRefCorr C P K (termWitnessRecord C P K)) ZξL.1 ZξL.2 = some C.barLClass := by
    rcases (term_lead_class_separation C P hK hL_mem.1 hL_mem.2.1 hL_mem.2.2.1 hL_mem.2.2.2.1).2 with
      ⟨hemp, _, _⟩ | ⟨_, hbar⟩
    · rw [hemp, Finset.card_empty] at hL_mem; omega
    · exact hbar
  exact bayesRisk_pos_of_two_pos_classes
    (noisyTermJointMass_nonneg C P hK (le_of_lt hp0) hpK (le_of_lt hv0) (le_of_lt hv1) hq0 (le_of_lt hq1)
      (mul_nonneg (le_of_lt hc_pos) (le_of_lt hp0)) (le_of_lt hcd1))
    C.barLClass_ne_zeroClass.symm
    (hpos_of_lead h0_mem.1 h0_mem.2.2.1 h0_mem.2.2.2.1 h0_cls)
    (hpos_of_lead hL_mem.1 hL_mem.2.2.1 hL_mem.2.2.2.1 hL_cls)

set_option maxHeartbeats 800000 in
/-- **Theorem S7 — Complete constructive theorem under destructive terminal data-qubit readout**:
for every admissible CSS code `C`, horizon `K ≥ 2`, fixed `c_data > 0`, any sequence `(p_j, q_j) → (0⁺, 0⁺)`
with `q_j^K / p_j → 0` (including every proportional ray `q_j = c p_j`), and any fixed `v_B ∈ (0, 1)`
with `F^term(v_B; c_data) > 0` (nonempty interval `(v_0, 1)` guaranteed by `term_boundary_signs`),
the relative minimax excess risk stays strictly bounded away from zero. -/
theorem theorem_S7_terminal_readout_relative_minimax {K : ℕ} (hK : 2 ≤ K)
    {p q : ℕ → ℝ} {c_data vB : ℝ}
    (hc_pos : 0 < c_data)
    (hvB_pos : 0 < vB) (hvB_lt1 : vB < 1)
    (hb_pos : 0 < termLimitingMargin C P K c_data vB)
    (hp_pos : ∀ᶠ j in atTop, 0 < p j)
    (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j)
    (hq_zero : Tendsto q atTop (𝓝 0))
    (hqK_o_p : Tendsto (fun j => q j ^ K / p j) atTop (𝓝 0)) :
    let a : ℝ := P0_term C P K c_data 0
    let b : ℝ := termLimitingMargin C P K c_data vB
    let B : ℝ := (Nat.choose n (C.halfDist + 1) : ℝ) * ((K : ℝ) + 1 + c_data) ^ (C.halfDist + 1)
    0 < a ∧ 0 < b ∧ 0 < B ∧ 0 < a * b / ((a + b) * B) ∧
    ∀ ε > 0, ∀ᶠ j in atTop,
      0 < bayesRisk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j)) ∧
      0 < bayesRisk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j)) ∧
      ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
        a * b / ((a + b) * B) - ε ≤
          max ((risk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j)) δ -
                bayesRisk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j))) /
                bayesRisk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j)))
              ((risk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j)) δ -
                bayesRisk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j))) /
                bayesRisk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j))) := by
  classical
  dsimp only
  set a : ℝ := P0_term C P K c_data 0
  set b : ℝ := termLimitingMargin C P K c_data vB
  set B : ℝ := (Nat.choose n (C.halfDist + 1) : ℝ) * ((K : ℝ) + 1 + c_data) ^ (C.halfDist + 1)
  have hbd := term_boundary_signs C P hK hc_pos
  have ha_pos : 0 < a := lt_of_lt_of_le (pow_pos hc_pos _) hbd.1
  have hB_pos : 0 < B := by
    have hn : C.halfDist + 1 ≤ n := by
      have hL : C.minLogical.card ≤ n := by simpa using Finset.card_le_univ C.minLogical
      rw [C.minLogical_card] at hL; omega
    have hchR : (0 : ℝ) < (Nat.choose n (C.halfDist + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    dsimp only [B]; positivity
  have hrel_pos : 0 < a * b / ((a + b) * B) := by positivity
  refine ⟨ha_pos, hb_pos, hB_pos, hrel_pos, ?_⟩
  intro ε hε
  have hcont : ContinuousAt (fun x : ℝ × ℝ => x.1 * x.2 / ((x.1 + x.2) * B)) (a, b) := by
    refine ContinuousAt.div (continuousAt_fst.mul continuousAt_snd)
      ((continuousAt_fst.add continuousAt_snd).mul continuousAt_const) ?_
    exact ne_of_gt (mul_pos (add_pos ha_pos hb_pos) hB_pos)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hcont ε hε
  let η : ℝ := min (δ0 / 4) (min (a / 4) (b / 4))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hall_lim : ∀ᶠ j in atTop, ∀ ℓ : C.LogicalClass, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |rescaledNoisyTermWitness C P K (p j) v (q j) (c_data * p j) ℓ -
        (if ℓ = C.zeroClass then P0_term C P K c_data v
         else if ℓ = C.barLClass then PL_term C P K c_data v else 0)| < η / 2 := by
    rw [Filter.eventually_all]
    intro ℓ
    exact term_witness_leading_limit C P hK hc_pos hp_pos hp_zero hq_nn hq_zero hqK_o_p ℓ (η / 2) (by positivity)
  have hA_cont : ∀ᶠ j in atTop,
      |P0_term C P K c_data (p j) - a| < η / 4 ∧ |PL_term C P K c_data (p j)| < η / 4 := by
    have hP0_c : Continuous (P0_term C P K c_data) := by
      unfold P0_term; exact continuous_finsetSum _ fun _ _ => by fun_prop
    have hPL_c : Continuous (PL_term C P K c_data) := by
      unfold PL_term; exact continuous_id.mul (continuous_finsetSum _ fun _ _ => by fun_prop)
    have h1 : Tendsto (fun j => |P0_term C P K c_data (p j) - a|) atTop (𝓝 0) := by
      simpa [a] using (((hP0_c.tendsto 0).comp hp_zero).sub (tendsto_const_nhds (x := a))).abs
    have h2 : Tendsto (fun j => |PL_term C P K c_data (p j)|) atTop (𝓝 0) := by
      simpa [hbd.2.1] using ((hPL_c.tendsto 0).comp hp_zero).abs
    have hη4 : 0 < η / 4 := by linarith
    exact ((tendsto_order.mp h1).2 (η / 4) hη4).and ((tendsto_order.mp h2).2 (η / 4) hη4)
  have hp_sm : ∀ᶠ j in atTop, ((K : ℝ) + 1) * p j ≤ 1 ∧ p j < 1 ∧ c_data * p j < 1 := by
    have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
    have h2 : ∀ᶠ j in atTop, p j < 1 / c_data := (tendsto_order.mp hp_zero).2 _ (by positivity)
    filter_upwards [h1, h2] with j hj1 hj2
    have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
    have h1' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj1
    have h2' := (lt_div_iff₀ hc_pos).mp hj2
    exact ⟨by linarith, by nlinarith, by linarith⟩
  have hq_lt1 : ∀ᶠ j in atTop, q j < 1 := (tendsto_order.mp hq_zero).2 1 (by norm_num)
  filter_upwards [hp_pos, hp_sm, hq_nn, hq_lt1, hall_lim, hA_cont]
    with j hpj ⟨hpjK, hpj1, hcd1⟩ hqj0 hqj1 hlim ⟨hA0, hAL⟩
  have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
  have hRA_pos := term_bayesRisk_pos C P hK hc_pos hpj hpjK hpj hpj1 hqj0 hqj1 hcd1
  have hRB_pos := term_bayesRisk_pos C P hK hc_pos hpj hpjK hvB_pos hvB_lt1 hqj0 hqj1 hcd1
  have hη_le_a4 : η ≤ a / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_b4 : η ≤ b / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hη_le_d4 : η ≤ δ0 / 4 := min_le_left _ _
  let a' : ℝ := a - 2 * η
  let b' : ℝ := b - 2 * η
  have ha'_pos : 0 < a' := by dsimp only [a']; linarith
  have hb'_pos : 0 < b' := by dsimp only [b']; linarith
  have hA_gap : ∀ ℓ : C.LogicalClass, ℓ ≠ C.zeroClass →
      a' * p j ^ (C.halfDist + 1) ≤
        maxClassMass (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j)) (termWitnessRecord C P K) -
        noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j) (termWitnessRecord C P K) ℓ := by
    intro ℓ hℓ0
    have h0 := hlim C.zeroClass (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    simp only [↓reduceIte] at h0
    have hℓ := hlim ℓ (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    have hle_max := le_maxClassMass (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j))
      (termWitnessRecord C P K) C.zeroClass
    have hsub_ge : a' ≤ rescaledNoisyTermWitness C P K (p j) (p j) (q j) (c_data * p j) C.zeroClass -
        rescaledNoisyTermWitness C P K (p j) (p j) (q j) (c_data * p j) ℓ := by
      by_cases hℓb : ℓ = C.barLClass
      · simp only [if_neg hℓ0, if_pos hℓb] at hℓ
        have := (abs_lt.mp h0).1; have := (abs_lt.mp hℓ).2
        have := (abs_lt.mp hA0).1; have := (abs_lt.mp hAL).2
        dsimp only [a']; linarith
      · simp only [if_neg hℓ0, if_neg hℓb] at hℓ
        have := (abs_lt.mp h0).1; have := (abs_lt.mp hℓ).2
        have := (abs_lt.mp hA0).1
        dsimp only [a']; linarith
    unfold rescaledNoisyTermWitness at hsub_ge
    rw [← sub_div, le_div_iff₀ hpm1_pos] at hsub_ge
    linarith
  have hB_gap :
      b' * p j ^ (C.halfDist + 1) ≤
        maxClassMass (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j)) (termWitnessRecord C P K) -
        noisyTermJointMass C P K (p j) vB (q j) (c_data * p j) (termWitnessRecord C P K) C.zeroClass := by
    have h0 := hlim C.zeroClass vB ⟨le_of_lt hvB_pos, le_of_lt hvB_lt1⟩
    simp only [↓reduceIte] at h0
    have hL := hlim C.barLClass vB ⟨le_of_lt hvB_pos, le_of_lt hvB_lt1⟩
    simp only [if_neg C.barLClass_ne_zeroClass, ↓reduceIte] at hL
    have hle_max := le_maxClassMass (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j))
      (termWitnessRecord C P K) C.barLClass
    have hsub_ge : b' ≤ rescaledNoisyTermWitness C P K (p j) vB (q j) (c_data * p j) C.barLClass -
        rescaledNoisyTermWitness C P K (p j) vB (q j) (c_data * p j) C.zeroClass := by
      have := (abs_lt.mp h0).2; have := (abs_lt.mp hL).1
      dsimp only [b', b, termLimitingMargin]; linarith
    unfold rescaledNoisyTermWitness at hsub_ge
    rw [← sub_div, le_div_iff₀ hpm1_pos] at hsub_ge
    linarith
  have hRA_ub := term_bayesRisk_le_union C P hK (le_of_lt hpj) hpjK (le_of_lt hpj) (le_of_lt hpj1)
    hqj0 (le_of_lt hqj1) (le_of_lt hc_pos) (le_of_lt hcd1)
  have hRB_ub := term_bayesRisk_le_union C P hK (le_of_lt hpj) hpjK (le_of_lt hvB_pos) (le_of_lt hvB_lt1)
    hqj0 (le_of_lt hqj1) (le_of_lt hc_pos) (le_of_lt hcd1)
  refine ⟨hRA_pos, hRB_pos, ?_⟩
  intro δ
  have habs := minimax_single_record_two_law
    (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j))
    (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j))
    (termWitnessRecord C P K) C.zeroClass
    (mul_pos ha'_pos hpm1_pos) (mul_pos hb'_pos hpm1_pos) hA_gap hB_gap δ
  have hden_pos : 0 < B * p j ^ (C.halfDist + 1) := mul_pos hB_pos hpm1_pos
  have hrat_eq :
      a' * b' / ((a' + b') * B) =
      ((a' * p j ^ (C.halfDist + 1)) * (b' * p j ^ (C.halfDist + 1)) /
        (a' * p j ^ (C.halfDist + 1) + b' * p j ^ (C.halfDist + 1))) /
      (B * p j ^ (C.halfDist + 1)) := by
    field_simp [ne_of_gt hpm1_pos, ne_of_gt hB_pos, ne_of_gt (add_pos ha'_pos hb'_pos)]
  have hmax_div :
      max (risk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j)) δ -
            bayesRisk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j)))
          (risk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j)) δ -
            bayesRisk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j))) /
        (B * p j ^ (C.halfDist + 1)) ≤
      max ((risk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j)) δ -
            bayesRisk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j))) /
            bayesRisk (noisyTermJointMass C P K (p j) (p j) (q j) (c_data * p j)))
          ((risk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j)) δ -
            bayesRisk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j))) /
            bayesRisk (noisyTermJointMass C P K (p j) vB (q j) (c_data * p j))) := by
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
    have h1 : |a' - a| = 2 * η := by dsimp only [a']; rw [show a - 2 * η - a = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    have h2 : |b' - b| = 2 * η := by dsimp only [b']; rw [show b - 2 * η - b = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h1, h2, max_self]; linarith
  have hclose := Real.dist_eq _ _ ▸ hδ0 hdist
  linarith [(abs_lt.mp hclose).1]

end TerminalReadoutSection

end RenewalQEC
