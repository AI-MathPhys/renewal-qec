import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.LiminfLimsup
import RenewalQEC.MathlibExt.BayesDecision
import RenewalQEC.CSSNonIdentifiability

/-!
# Fixed-Code Relative Minimax Risk for Arbitrary-Rate CSS Codes (Corollary S2)

This file formalizes **Supplementary Corollary S2** (`cor:css_relative_risk`, Main Eq. (4),
SI Section A.3 `supp:css_relative_risk`) from *Temporal fault memory and the limits of local noise
calibration in quantum error correction*.

## Main results

Under the assumptions of Main Theorem 2 (`CSSCode n r` encoding arbitrary `k ≥ 1` logical qubits,
odd `X`-distance `d_X = 2m + 1 ≥ 3`, no weight-1 `X`-stabilizers, fixed minimum-weight logical
`Lbar` with witness partition `P = (S₁, S₂, R)`, fixed calibration horizon `K ≥ 2`, and the
`K`-round indistinguishable dead-time renewal pair `Law_A` with `v_A = p` and `Law_B` with any
fixed `v_B ∈ (v_*, 1)`):
1. **Per-round minimum-weight decoder and spatial Bernoulli union bound** (`css_bayesRisk_le_union`):
   without assuming temporal independence,
   `R_h* ≤ R_h(δ_MW) ≤ (K + 1) · C(n, m + 1) · p^{m+1} = B p^{m+1}`.
2. **Strict positivity of Bayes risk** (`css_bayesRisk_pos`): for all sufficiently small `p > 0`,
   both `R_A* > 0` and `R_B* > 0`.
3. **Absolute excess-risk lower bound** (`css_relative_risk_corollary`, SI Eq. (S22)):
   `liminf_{p → 0⁺} (min_δ max_h (R_h(δ) - R_h*)) / p^{m+1} ≥ a b / (a + b)`, where `a = N₀` and
   `b = (1 - v_B)^m [(N₀ + N_{ℓ(Lbar)}) v_B - N₀] > 0`.
4. **Relative minimax excess-risk lower bound** (`css_relative_risk_corollary`, Main Eq. (4)
   / SI Eq. (S23)):
   `liminf_{p → 0⁺} min_δ max_h (R_h(δ) - R_h*) / R_h* ≥ a b / ((a + b) B) > 0`, attained by a
   common randomized minimax decoder on genuine `K`-round indistinguishable `WaitingTimeLaw`s
   `Law_A` and `Law_B` (`css_relative_risk_waitingTimeLaws`).
-/

open scoped BigOperators Topology
open Filter

namespace RenewalQEC

section CSSRelativeRiskSection

variable {n r : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

instance cssLogicalClass_nonempty : Nonempty C.LogicalClass := ⟨C.zeroClass⟩

/-! ### 1. Full `(K + 1)`-round CSS joint mass table -/

/-- The syndrome of `terminalErr Z` is determined solely by `cssSyndromeRecord C Z`. -/
lemma syndrome_totalSymmDiff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Finset (Fin n)) (j : Fin r) :
    C.syndrome (totalSymmDiff s f) j =
      decide ((s.filter fun t => C.syndrome (f t) j = true).card % 2 = 1) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [totalSymmDiff_empty]
    simp [(C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty]
  | insert a t hat ih =>
    rw [totalSymmDiff_insert hat, C.syndrome_symmDiff]
    dsimp only
    rw [ih]
    have hfilt : (insert a t).filter (fun x => C.syndrome (f x) j = true) =
        if C.syndrome (f a) j = true then insert a (t.filter fun x => C.syndrome (f x) j = true)
        else t.filter fun x => C.syndrome (f x) j = true := Finset.filter_insert _ _ _
    have hanot : a ∉ t.filter (fun x => C.syndrome (f x) j = true) :=
      fun h => hat (Finset.mem_filter.mp h).1
    rw [hfilt]
    cases ha : C.syndrome (f a) j
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    · simp only [↓reduceIte, Finset.card_insert_of_notMem hanot, Bool.true_xor]
      generalize (t.filter fun x => C.syndrome (f x) j = true).card = k
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]

lemma syndrome_terminalErr_eq_of_record_eq {T : ℕ} {Z₁ Z₂ : Fin n → Fin T → Bool}
    (hrec : cssSyndromeRecord C Z₁ = cssSyndromeRecord C Z₂) :
    C.syndrome (terminalErr Z₁) = C.syndrome (terminalErr Z₂) := by
  funext j
  unfold terminalErr
  rw [syndrome_totalSymmDiff, syndrome_totalSymmDiff]
  have hfeq : (Finset.univ.filter fun t : Fin T => C.syndrome (roundSupp Z₁ t) j = true) =
      Finset.univ.filter fun t : Fin T => C.syndrome (roundSupp Z₂ t) j = true := by
    ext t
    have ht := congrFun (congrFun hrec t) j
    simp only [cssSyndromeRecord] at ht
    simp [ht]
  rw [hfeq]

/-- Reference correction `refFor C P K y` for every `(K + 1)`-round syndrome record `y`:
on the witness record `witnessRecord P K`, equals `P.S₁ ∪ P.S₂`; on every other realizable record,
equals `terminalErr Z₀` for a compatible trajectory `Z₀`. -/
noncomputable def cssRefCorr (K : ℕ) (y : Fin (K + 1) → Fin r → Bool) : Finset (Fin n) := by
  classical
  exact if y = witnessRecord P K then P.S₁ ∪ P.S₂
    else if h : ∃ Z : Fin n → Fin (K + 1) → Bool, cssSyndromeRecord C Z = y then
      terminalErr h.choose
    else ∅

lemma cssRefCorr_witness (K : ℕ) :
    cssRefCorr C P K (witnessRecord P K) = P.S₁ ∪ P.S₂ := by
  classical
  unfold cssRefCorr; rw [if_pos rfl]

lemma cssRefCorr_compat {K : ℕ} (hK : 2 ≤ K) {Z : Fin n → Fin (K + 1) → Bool}
    {y : Fin (K + 1) → Fin r → Bool} (hrec : cssSyndromeRecord C Z = y) :
    C.inKer (symmDiff (terminalErr Z) (cssRefCorr C P K y)) := by
  classical
  unfold cssRefCorr
  by_cases hy : y = witnessRecord P K
  · rw [if_pos hy]
    exact (witness_compatible_decomp C P hK (hrec.trans hy)).2.2.2.2.2
  · rw [if_neg hy]
    have hex : ∃ Z' : Fin n → Fin (K + 1) → Bool, cssSyndromeRecord C Z' = y := ⟨Z, hrec⟩
    rw [dif_pos hex, ← C.syndrome_eq_iff_symmDiff_inKer]
    exact syndrome_terminalErr_eq_of_record_eq C (hrec.trans hex.choose_spec.symm)

/-- Full `(K + 1)`-round joint mass table `W(y, ℓ)` over all syndrome records
`y : Fin (K + 1) → Fin r → Bool` and all `2^k` logical classes `ℓ : C.LogicalClass`. -/
noncomputable def cssJointMass (K : ℕ) (p v : ℝ)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
      cssSyndromeRecord C Z = y ∧ cssTrajClass C (cssRefCorr C P K y) Z = some ℓ),
    multiWordProb p (cssDeadTimeRet K v) Z

/-- Full `(K + 1)`-round joint mass table induced directly by any stationary `WaitingTimeLaw` `W`. -/
noncomputable def cssJointMassOfLaw (K : ℕ) (W : WaitingTimeLaw)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
      cssSyndromeRecord C Z = y ∧ cssTrajClass C (cssRefCorr C P K y) Z = some ℓ),
    multiWordProb W.rate (returnProb W.pmf) Z

lemma cssJointMassOfLaw_deadTime {K : ℕ} (hK : 2 ≤ K) (W : WaitingTimeLaw)
    {p v : ℝ} (hp : W.rate = p)
    (h0 : ∀ k, 1 ≤ k → k < K → returnProb W.pmf k = 0)
    (hretK : returnProb W.pmf K = v) :
    cssJointMassOfLaw C P K W = cssJointMass C P K p v := by
  funext y ℓ
  unfold cssJointMassOfLaw cssJointMass
  exact Finset.sum_congr rfl fun Z _ =>
    multiWordProb_deadTime_eq_cssDeadTimeRet hK W hp h0 hretK Z

lemma cssJointMass_witness (K : ℕ) (p v : ℝ) (ℓ : C.LogicalClass) :
    cssJointMass C P K p v (witnessRecord P K) ℓ = cssWitnessMass C P K p v ℓ := by
  unfold cssJointMass cssWitnessMass
  rw [cssRefCorr_witness]

lemma cssJointMass_nonneg {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) :
    0 ≤ cssJointMass C P K p v y ℓ :=
  Finset.sum_nonneg fun Z _ => multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Z

/-- Exact evaluation of `risk (cssJointMass C P K p v) δ` as a trajectory sum for any deterministic
decoder `δ = deterministicDecoder f`. -/
lemma risk_cssJointMass_deterministic {K : ℕ} (hK : 2 ≤ K) (p v : ℝ)
    (f : (Fin (K + 1) → Fin r → Bool) → C.LogicalClass) :
    risk (cssJointMass C P K p v) (deterministicDecoder f) =
      ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
          cssTrajClass C (cssRefCorr C P K (cssSyndromeRecord C Z)) Z ≠
            some (f (cssSyndromeRecord C Z))),
        multiWordProb p (cssDeadTimeRet K v) Z := by
  unfold risk cssJointMass deterministicDecoder
  have hrec_term : ∀ y : Fin (K + 1) → Fin r → Bool,
      ∑ ℓ : C.LogicalClass,
        (∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            cssSyndromeRecord C Z = y ∧ cssTrajClass C (cssRefCorr C P K y) Z = some ℓ),
          multiWordProb p (cssDeadTimeRet K v) Z) *
          (1 - if ℓ = f y then (1 : ℝ) else 0) =
      ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
          cssSyndromeRecord C Z = y ∧
            cssTrajClass C (cssRefCorr C P K y) Z ≠ some (f y)),
        multiWordProb p (cssDeadTimeRet K v) Z := by
    intro y
    have hite : ∀ ℓ : C.LogicalClass,
        (∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            cssSyndromeRecord C Z = y ∧ cssTrajClass C (cssRefCorr C P K y) Z = some ℓ),
          multiWordProb p (cssDeadTimeRet K v) Z) *
          (1 - if ℓ = f y then (1 : ℝ) else 0) =
        if ℓ ≠ f y then
          ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            cssSyndromeRecord C Z = y ∧ cssTrajClass C (cssRefCorr C P K y) Z = some ℓ),
            multiWordProb p (cssDeadTimeRet K v) Z
        else 0 := by
      intro ℓ
      by_cases h : ℓ = f y
      · simp [h]
      · simp [h]
    simp_rw [hite, ← Finset.sum_filter]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Z
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ℓ', hℓ'ne, hrec, hcls⟩
        refine ⟨hrec, ?_⟩
        rw [hcls]; intro h; exact hℓ'ne (Option.some.inj h)
      · rintro ⟨hrec, hne⟩
        have hker := cssRefCorr_compat C P hK hrec
        have hcls : cssTrajClass C (cssRefCorr C P K y) Z = some (C.classOf _ hker) := by
          unfold cssTrajClass; rw [dif_pos hker]
        refine ⟨C.classOf _ hker, ?_, hrec, hcls⟩
        intro heq; apply hne; rw [hcls, heq]
    · intro ℓ₁ _ ℓ₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro Z h1 h2
      have c1 := (Finset.mem_filter.mp h1).2.2
      have c2 := (Finset.mem_filter.mp h2).2.2
      exact hne (Option.some.inj (c1.symm.trans c2))
  simp_rw [hrec_term]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Z
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl, hne⟩; exact hne
    · intro hne; exact ⟨cssSyndromeRecord C Z, rfl, hne⟩
  · intro y₁ _ y₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro Z h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-! ### 2. Per-round minimum-weight decoder and spatial Bernoulli union bound -/

/-- Minimum-weight single-round correction: returns a support of weight `≤ m` matching syndrome `s`
when one exists, and `∅` otherwise. -/
noncomputable def mwRoundCorr (s : Fin r → Bool) : Finset (Fin n) := by
  classical
  exact if h : ∃ e : Finset (Fin n), C.syndrome e = s ∧ e.card ≤ C.halfDist then h.choose else ∅

/-- Per-round minimum-weight decoder `δ_MW` (SI Section A.6): sums per-round minimum-weight
corrections modulo 2 and outputs the resulting logical coset relative to `cssRefCorr`. -/
noncomputable def mwDecoderFun (K : ℕ) (y : Fin (K + 1) → Fin r → Bool) : C.LogicalClass := by
  classical
  let eTot := totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t))
  exact if h : C.inKer (symmDiff eTot (cssRefCorr C P K y)) then C.classOf _ h else C.zeroClass

lemma mwDecoderFun_correct_of_low_weight {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool}
    (hlow : ∀ t : Fin (K + 1), (roundSupp Z t).card ≤ C.halfDist) :
    cssTrajClass C (cssRefCorr C P K (cssSyndromeRecord C Z)) Z =
      some (mwDecoderFun C P K (cssSyndromeRecord C Z)) := by
  classical
  set y := cssSyndromeRecord C Z
  have hround_stab : ∀ t : Fin (K + 1), symmDiff (roundSupp Z t) (mwRoundCorr C (y t)) ∈ C.stabX := by
    intro t
    have hex : ∃ e : Finset (Fin n), C.syndrome e = y t ∧ e.card ≤ C.halfDist :=
      ⟨roundSupp Z t, rfl, hlow t⟩
    have hmw_spec : C.syndrome (mwRoundCorr C (y t)) = y t ∧ (mwRoundCorr C (y t)).card ≤ C.halfDist := by
      unfold mwRoundCorr; rw [dif_pos hex]; exact hex.choose_spec
    have hker : C.inKer (symmDiff (roundSupp Z t) (mwRoundCorr C (y t))) :=
      (C.syndrome_eq_iff_symmDiff_inKer _ _).mp hmw_spec.1.symm
    have hcard : (symmDiff (roundSupp Z t) (mwRoundCorr C (y t))).card < 2 * C.halfDist + 1 := by
      have htri := card_symmDiff_le_add (roundSupp Z t) (mwRoundCorr C (y t))
      have h1 := hlow t
      have h2 := hmw_spec.2
      omega
    exact C.mem_stabX_of_inKer_of_card_lt hker hcard
  have htot_diff : symmDiff (terminalErr Z)
      (totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t))) =
      totalSymmDiff (Finset.univ : Finset (Fin (K + 1)))
        (fun t => symmDiff (roundSupp Z t) (mwRoundCorr C (y t))) := by
    unfold terminalErr
    -- Prove by induction on `s : Finset (Fin (K + 1))`.
    suffices h : ∀ s : Finset (Fin (K + 1)),
        symmDiff (totalSymmDiff s (roundSupp Z)) (totalSymmDiff s (fun t => mwRoundCorr C (y t))) =
          totalSymmDiff s (fun t => symmDiff (roundSupp Z t) (mwRoundCorr C (y t))) from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp [totalSymmDiff_empty]
    | insert a t hat ih =>
      rw [totalSymmDiff_insert hat, totalSymmDiff_insert hat, totalSymmDiff_insert hat, ← ih]
      set X := roundSupp Z a
      set Y := totalSymmDiff t (roundSupp Z)
      set U := mwRoundCorr C (y a)
      set V := totalSymmDiff t (fun x => mwRoundCorr C (y x))
      calc symmDiff (symmDiff X Y) (symmDiff U V)
          = symmDiff X (symmDiff Y (symmDiff U V)) := symmDiff_assoc _ _ _
        _ = symmDiff X (symmDiff U (symmDiff Y V)) := by
              rw [← symmDiff_assoc Y, symmDiff_comm Y U, symmDiff_assoc]
        _ = symmDiff (symmDiff X U) (symmDiff Y V) := (symmDiff_assoc _ _ _).symm
  have htot_stab : symmDiff (terminalErr Z)
      (totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t))) ∈ C.stabX := by
    rw [htot_diff]
    exact C.totalSymmDiff_mem_stabX _ _ fun t _ => hround_stab t
  have hkerZ : C.inKer (symmDiff (terminalErr Z) (cssRefCorr C P K y)) :=
    cssRefCorr_compat C P hK (rfl : cssSyndromeRecord C Z = y)
  have hkerMW : C.inKer (symmDiff
      (totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t)))
      (cssRefCorr C P K y)) := by
    have hst_ker : C.inKer (symmDiff (terminalErr Z)
        (totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t)))) :=
      C.stabX_subset_ker _ htot_stab
    have heq : symmDiff (totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t)))
        (cssRefCorr C P K y) =
        symmDiff (symmDiff (terminalErr Z)
          (totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t))))
          (symmDiff (terminalErr Z) (cssRefCorr C P K y)) := by
      rw [symmDiff_comm (terminalErr Z) (totalSymmDiff _ _), symmDiff_assoc,
        symmDiff_symmDiff_cancel_left]
    rw [heq]
    exact C.inKer_symmDiff hst_ker hkerZ
  unfold cssTrajClass mwDecoderFun
  rw [dif_pos hkerZ, dif_pos hkerMW, Option.some.injEq, C.classOf_eq_iff]
  have hcancel : symmDiff (symmDiff (terminalErr Z) (cssRefCorr C P K y))
      (symmDiff (totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t)))
        (cssRefCorr C P K y)) =
      symmDiff (terminalErr Z)
        (totalSymmDiff (Finset.univ : Finset (Fin (K + 1))) (fun t => mwRoundCorr C (y t))) := by
    rw [symmDiff_assoc, symmDiff_comm (cssRefCorr C P K y), symmDiff_symmDiff_cancel_right]
  rw [hcancel]
  exact htot_stab

/-- **Spatial Bernoulli cylinder probability at a single round `t`** (requires NO temporal
independence, only spatial independence and marginal fault rate `p`):
for any subset `S ⊆ Fin n`, `P(∀ q ∈ S, Z_{q,t} = 1) = p^{|S|}`. -/
lemma sum_multiWordProb_round_subset {T : ℕ} (p : ℝ) (r : ℕ → ℝ)
    (t : Fin T) (S : Finset (Fin n)) :
    ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin T → Bool => S ⊆ roundSupp Z t),
      multiWordProb p r Z = p ^ S.card := by
  let f : Fin n → (Fin T → Bool) → ℝ := fun q z =>
    if q ∈ S then (if z t = true then wordProb p r z else 0) else wordProb p r z
  have hfilt : ∀ Z : Fin n → Fin T → Bool,
      (if S ⊆ roundSupp Z t then multiWordProb p r Z else 0) = ∏ q : Fin n, f q (Z q) := by
    intro Z
    by_cases hS : S ⊆ roundSupp Z t
    · rw [if_pos hS]
      unfold multiWordProb
      refine Finset.prod_congr rfl fun q _ => ?_
      dsimp only [f]
      by_cases hq : q ∈ S
      · have hzt : Z q t = true := by simpa [roundSupp] using hS hq
        rw [if_pos hq, if_pos hzt]
      · rw [if_neg hq]
    · rw [if_neg hS]
      have hex : ∃ q ∈ S, Z q t ≠ true := by
        by_contra hall; push Not at hall
        exact hS fun q hq => by simp [roundSupp, hall q hq]
      rcases hex with ⟨q, hqS, hqnt⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
      simp [f, hqS, hqnt]
  rw [Finset.sum_filter]
  simp_rw [hfilt]
  rw [← Fintype.prod_sum]
  have hsite : ∀ q : Fin n, ∑ z : Fin T → Bool, f q z = if q ∈ S then p else 1 := by
    intro q
    dsimp only [f]
    by_cases hq : q ∈ S
    · simp only [hq, ↓reduceIte, ← Finset.sum_filter]
      exact sum_wordProb_at_round p r t
    · simp only [hq, ↓reduceIte]
      exact sum_wordProb p r
  simp_rw [hsite]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hf : Finset.univ.filter (fun q : Fin n => q ∈ S) = S := by ext q; simp
  rw [hf]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith
    linarith

/-- **Spatial Bernoulli union bound on the per-round minimum-weight decoder risk (SI Section A.6)**:
`R(δ_MW) ≤ (K + 1) · C(n, m + 1) · p^{m+1}`. -/
theorem css_risk_mwDecoder_le_union {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    risk (cssJointMass C P K p v) (deterministicDecoder (mwDecoderFun C P K)) ≤
      (((K + 1) * Nat.choose n (C.halfDist + 1) : ℕ) : ℝ) * p ^ (C.halfDist + 1) := by
  have hnn : ∀ Z : Fin n → Fin (K + 1) → Bool, 0 ≤ multiWordProb p (cssDeadTimeRet K v) Z :=
    multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1
  rw [risk_cssJointMass_deterministic C P hK]
  set E_err := Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
    cssTrajClass C (cssRefCorr C P K (cssSyndromeRecord C Z)) Z ≠
      some (mwDecoderFun C P K (cssSyndromeRecord C Z))
  set E_bad := Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
    ∃ t : Fin (K + 1), C.halfDist + 1 ≤ (roundSupp Z t).card
  have hsub_bad : E_err ⊆ E_bad := by
    intro Z hZ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hall
    push Not at hall
    have hlow : ∀ t : Fin (K + 1), (roundSupp Z t).card ≤ C.halfDist := fun t => by
      have := hall t; omega
    exact (Finset.mem_filter.mp hZ).2 (mwDecoderFun_correct_of_low_weight C P hK hlow)
  have h1 : ∑ Z ∈ E_err, multiWordProb p (cssDeadTimeRet K v) Z ≤
      ∑ Z ∈ E_bad, multiWordProb p (cssDeadTimeRet K v) Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun Z _ _ => hnn Z
  have h2 : ∑ Z ∈ E_bad, multiWordProb p (cssDeadTimeRet K v) Z ≤
      ∑ t : Fin (K + 1),
        ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
          C.halfDist + 1 ≤ (roundSupp Z t).card),
          multiWordProb p (cssDeadTimeRet K v) Z := by
    have hunion : E_bad ⊆ Finset.univ.biUnion (fun t : Fin (K + 1) =>
        Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
          C.halfDist + 1 ≤ (roundSupp Z t).card)) := by
      intro Z hZ
      rcases (Finset.mem_filter.mp hZ).2 with ⟨t, ht⟩
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    calc ∑ Z ∈ E_bad, multiWordProb p (cssDeadTimeRet K v) Z
        ≤ ∑ Z ∈ Finset.univ.biUnion (fun t : Fin (K + 1) =>
            Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
              C.halfDist + 1 ≤ (roundSupp Z t).card)),
            multiWordProb p (cssDeadTimeRet K v) Z :=
          Finset.sum_le_sum_of_subset_of_nonneg hunion fun Z _ _ => hnn Z
      _ ≤ ∑ t : Fin (K + 1),
            ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
              C.halfDist + 1 ≤ (roundSupp Z t).card),
              multiWordProb p (cssDeadTimeRet K v) Z :=
          sum_biUnion_le_of_nonneg _ _ hnn
  have h3 : ∀ t : Fin (K + 1),
      ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
        C.halfDist + 1 ≤ (roundSupp Z t).card),
        multiWordProb p (cssDeadTimeRet K v) Z ≤
      (Nat.choose n (C.halfDist + 1) : ℝ) * p ^ (C.halfDist + 1) := by
    intro t
    have hcov : Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
        C.halfDist + 1 ≤ (roundSupp Z t).card) ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1)).biUnion
        (fun S => Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool => S ⊆ roundSupp Z t) := by
      intro Z hZ
      have hge := (Finset.mem_filter.mp hZ).2
      rcases Finset.exists_subset_card_eq hge with ⟨S, hSsub, hScard⟩
      exact Finset.mem_biUnion.mpr
        ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSsub⟩⟩
    calc ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            C.halfDist + 1 ≤ (roundSupp Z t).card),
            multiWordProb p (cssDeadTimeRet K v) Z
        ≤ ∑ Z ∈ ((Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1)).biUnion
            (fun S => Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool => S ⊆ roundSupp Z t),
            multiWordProb p (cssDeadTimeRet K v) Z :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun Z _ _ => hnn Z
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1),
            ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool => S ⊆ roundSupp Z t),
              multiWordProb p (cssDeadTimeRet K v) Z :=
          sum_biUnion_le_of_nonneg _ _ hnn
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (C.halfDist + 1),
            p ^ (C.halfDist + 1) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [sum_multiWordProb_round_subset, (Finset.mem_powersetCard.mp hS).2]
      _ = (Nat.choose n (C.halfDist + 1) : ℝ) * p ^ (C.halfDist + 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  calc ∑ Z ∈ E_err, multiWordProb p (cssDeadTimeRet K v) Z
      ≤ ∑ Z ∈ E_bad, multiWordProb p (cssDeadTimeRet K v) Z := h1
    _ ≤ ∑ t : Fin (K + 1),
          ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            C.halfDist + 1 ≤ (roundSupp Z t).card),
            multiWordProb p (cssDeadTimeRet K v) Z := h2
    _ ≤ ∑ _t : Fin (K + 1), (Nat.choose n (C.halfDist + 1) : ℝ) * p ^ (C.halfDist + 1) :=
        Finset.sum_le_sum fun t _ => h3 t
    _ = (((K + 1) * Nat.choose n (C.halfDist + 1) : ℕ) : ℝ) * p ^ (C.halfDist + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring

/-- **Spatial Bernoulli union bound on the Bayes block-error risk (SI Section A.6)**:
`R* ≤ R(δ_MW) ≤ (K + 1) · C(n, m + 1) · p^{m+1}`. -/
theorem css_bayesRisk_le_union {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    bayesRisk (cssJointMass C P K p v) ≤
      (((K + 1) * Nat.choose n (C.halfDist + 1) : ℕ) : ℝ) * p ^ (C.halfDist + 1) :=
  le_trans (bayesRisk_le_risk (cssJointMass C P K p v) (deterministicDecoder (mwDecoderFun C P K)))
    (css_risk_mwDecoder_le_union C P hK hp0 hpK hv0 hv1)

/-- Strict positivity of Bayes block-error risk for `0 < p < 1/(K+1)` and `0 < v < 1`:
on `witnessRecord P K`, both `0` and `ℓ(Lbar)` carry strictly positive joint mass. -/
theorem css_bayesRisk_pos {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 < p) (hpK : ((K : ℝ) + 1) * p < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < bayesRisk (cssJointMass C P K p v) := by
  have hpK_le : ((K : ℝ) + 1) * p ≤ 1 := le_of_lt hpK
  have hW_nn : ∀ y ℓ, 0 ≤ cssJointMass C P K p v y ℓ :=
    cssJointMass_nonneg C P hK (le_of_lt hp0) hpK_le (le_of_lt hv0) (le_of_lt hv1)
  have ha_pos : 0 < 1 - ((K : ℝ) + 1) * p + p * v := by nlinarith
  have h1mv_pos : 0 < 1 - v := sub_pos.mpr hv1
  have hN0_pos : (0 : ℝ) < cssMult C P C.zeroClass := by
    exact_mod_cast (by have := cssMult_zero_pos C P; omega : 0 < cssMult C P C.zeroClass)
  have hN1_pos : (0 : ℝ) < cssMult C P C.barLClass := by
    exact_mod_cast (by have := cssMult_barL_pos C P; omega : 0 < cssMult C P C.barLClass)
  have hW0_pos : 0 < cssJointMass C P K p v (witnessRecord P K) C.zeroClass := by
    rw [cssJointMass_witness, cssWitnessMass_exact_decomp C P hK p v C.zeroClass, if_pos rfl]
    have hlead : 0 < (cssMult C P C.zeroClass : ℝ) * p ^ (C.halfDist + 1) *
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * (1 - v) ^ (C.halfDist + 1) := by
      positivity
    have hsub : 0 ≤ p ^ (C.halfDist + 2) *
        ∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v :=
      mul_nonneg (pow_nonneg (le_of_lt hp0) _)
        (Finset.sum_nonneg fun Z _ => (subleadTerm_mem_Icc C (le_of_lt hp0) hpK_le (le_of_lt hv0) (le_of_lt hv1)).1)
    linarith
  have hWL_pos : 0 < cssJointMass C P K p v (witnessRecord P K) C.barLClass := by
    rw [cssJointMass_witness, cssWitnessMass_exact_decomp C P hK p v C.barLClass,
      if_neg C.barLClass_ne_zeroClass, if_pos rfl]
    have hlead : 0 < (cssMult C P C.barLClass : ℝ) * p ^ (C.halfDist + 1) *
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * (1 - v) ^ C.halfDist * v := by
      positivity
    have hsub : 0 ≤ p ^ (C.halfDist + 2) *
        ∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v :=
      mul_nonneg (pow_nonneg (le_of_lt hp0) _)
        (Finset.sum_nonneg fun Z _ => (subleadTerm_mem_Icc C (le_of_lt hp0) hpK_le (le_of_lt hv0) (le_of_lt hv1)).1)
    linarith
  exact bayesRisk_pos_of_two_pos_classes hW_nn C.barLClass_ne_zeroClass.symm hW0_pos hWL_pos

/-! ### 3. Corollary S2 (`cor:css_relative_risk`, Main Eq. (4), SI Eqs. (S22)–(S23)) -/

/-- Worst-case absolute excess risk across any two `WaitingTimeLaw`s `WA, WB`. -/
noncomputable def cssMaxAbsExcessRiskOfLaws (K : ℕ) (WA WB : WaitingTimeLaw)
    (δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass) : ℝ :=
  max (risk (cssJointMassOfLaw C P K WA) δ - bayesRisk (cssJointMassOfLaw C P K WA))
      (risk (cssJointMassOfLaw C P K WB) δ - bayesRisk (cssJointMassOfLaw C P K WB))

/-- Minimax absolute excess risk across `WA, WB` over all common randomized decoders `δ`. -/
noncomputable def cssMinimaxAbsExcessRiskOfLaws (K : ℕ) (WA WB : WaitingTimeLaw) : ℝ :=
  sInf (Set.range (cssMaxAbsExcessRiskOfLaws C P K WA WB))

/-- Worst-case relative excess risk across any two `WaitingTimeLaw`s `WA, WB`. -/
noncomputable def cssMaxRelExcessRiskOfLaws (K : ℕ) (WA WB : WaitingTimeLaw)
    (δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass) : ℝ :=
  max ((risk (cssJointMassOfLaw C P K WA) δ - bayesRisk (cssJointMassOfLaw C P K WA)) /
        bayesRisk (cssJointMassOfLaw C P K WA))
      ((risk (cssJointMassOfLaw C P K WB) δ - bayesRisk (cssJointMassOfLaw C P K WB)) /
        bayesRisk (cssJointMassOfLaw C P K WB))

/-- Minimax relative excess risk across `WA, WB` over all common randomized decoders `δ`. -/
noncomputable def cssMinimaxRelExcessRiskOfLaws (K : ℕ) (WA WB : WaitingTimeLaw) : ℝ :=
  sInf (Set.range (cssMaxRelExcessRiskOfLaws C P K WA WB))

/-- Exact attainment (`min_δ = inf_δ`) of both absolute and relative minimax excess risk over
`RandomizedDecoder` for any two stationary `WaitingTimeLaw`s `WA, WB`. -/
theorem css_exists_minimax_decoders (K : ℕ) (WA WB : WaitingTimeLaw) :
    (∃ δA : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
      (∀ δ, cssMaxAbsExcessRiskOfLaws C P K WA WB δA ≤ cssMaxAbsExcessRiskOfLaws C P K WA WB δ) ∧
      cssMaxAbsExcessRiskOfLaws C P K WA WB δA = cssMinimaxAbsExcessRiskOfLaws C P K WA WB) ∧
    (∃ δR : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
      (∀ δ, cssMaxRelExcessRiskOfLaws C P K WA WB δR ≤ cssMaxRelExcessRiskOfLaws C P K WA WB δ) ∧
      cssMaxRelExcessRiskOfLaws C P K WA WB δR = cssMinimaxRelExcessRiskOfLaws C P K WA WB) := by
  let JA := cssJointMassOfLaw C P K WA
  let JB := cssJointMassOfLaw C P K WB
  have hcontAbs : Continuous (fun f : (Fin (K + 1) → Fin r → Bool) → C.LogicalClass → ℝ =>
      max ((∑ y, ∑ ℓ, JA y ℓ * (1 - f y ℓ)) - bayesRisk JA)
          ((∑ y, ∑ ℓ, JB y ℓ * (1 - f y ℓ)) - bayesRisk JB)) :=
    ((continuous_risk_table JA).sub continuous_const).max
      ((continuous_risk_table JB).sub continuous_const)
  have hcontRel : Continuous (fun f : (Fin (K + 1) → Fin r → Bool) → C.LogicalClass → ℝ =>
      max (((∑ y, ∑ ℓ, JA y ℓ * (1 - f y ℓ)) - bayesRisk JA) / bayesRisk JA)
          (((∑ y, ∑ ℓ, JB y ℓ * (1 - f y ℓ)) - bayesRisk JB) / bayesRisk JB)) :=
    (((continuous_risk_table JA).sub continuous_const).div_const _).max
      (((continuous_risk_table JB).sub continuous_const).div_const _)
  exact ⟨exists_min_over_randomizedDecoders hcontAbs, exists_min_over_randomizedDecoders hcontRel⟩

/-- Worst-case absolute excess risk across `Law_A` (`v_A = p`) and `Law_B` (`v_B`) for a common
randomized decoder `δ`. -/
noncomputable def cssMaxAbsExcessRisk (K : ℕ) (p vB : ℝ)
    (δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass) : ℝ :=
  max (risk (cssJointMass C P K p p) δ - bayesRisk (cssJointMass C P K p p))
      (risk (cssJointMass C P K p vB) δ - bayesRisk (cssJointMass C P K p vB))

/-- Minimax absolute excess risk over all common randomized decoders `δ`. -/
noncomputable def cssMinimaxAbsExcessRisk (K : ℕ) (p vB : ℝ) : ℝ :=
  sInf (Set.range (cssMaxAbsExcessRisk C P K p vB))

/-- Worst-case relative excess risk across `Law_A` and `Law_B` for a common randomized decoder `δ`. -/
noncomputable def cssMaxRelExcessRisk (K : ℕ) (p vB : ℝ)
    (δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass) : ℝ :=
  max ((risk (cssJointMass C P K p p) δ - bayesRisk (cssJointMass C P K p p)) /
        bayesRisk (cssJointMass C P K p p))
      ((risk (cssJointMass C P K p vB) δ - bayesRisk (cssJointMass C P K p vB)) /
        bayesRisk (cssJointMass C P K p vB))

/-- Minimax relative excess risk over all common randomized decoders `δ`. -/
noncomputable def cssMinimaxRelExcessRisk (K : ℕ) (p vB : ℝ) : ℝ :=
  sInf (Set.range (cssMaxRelExcessRisk C P K p vB))

/-- Helper: `B = (K + 1) * C(n, m + 1) > 0` for every admissible CSS code (since `2m + 1 ≤ n`). -/
lemma cssUnionConst_pos (K : ℕ) :
    (0 : ℝ) < (((K + 1) * Nat.choose n (C.halfDist + 1) : ℕ) : ℝ) := by
  have hn_ge : 2 * C.halfDist + 1 ≤ n := by
    have h := Finset.card_le_univ C.minLogical
    rw [C.minLogical_card, Fintype.card_fin] at h
    exact h
  have hch : 0 < Nat.choose n (C.halfDist + 1) :=
    Nat.choose_pos (by omega)
  have hprod : 0 < (K + 1) * Nat.choose n (C.halfDist + 1) := Nat.mul_pos (Nat.succ_pos K) hch
  exact_mod_cast hprod

/-- **Supplementary Corollary S2 (`cor:css_relative_risk`, Main Eq. (4), SI Eqs. (S22)–(S23))**:
Fix an admissible CSS code `C`, minimum-weight logical `Lbar` with witness partition `P`, horizon
`K ≥ 2`, and any `v_B ∈ (v_*, 1)`. With positive constants
`a = N₀`, `b = (1 - v_B)^m [(N₀ + N_{ℓ(Lbar)}) v_B - N₀]`, and `B = (K + 1) C(n, m + 1)`:
1. **Absolute excess risk** (SI Eq. (S22)):
   for every `ε > 0`, eventually as `p → 0⁺`,
   `a b / (a + b) - ε ≤ (inf_δ max_h (R_h(δ) - R_h*)) / p^{m+1}`,
   and hence `a b / (a + b) ≤ liminf_{p → 0⁺} (inf_δ max_h (R_h(δ) - R_h*)) / p^{m+1}`.
2. **Relative minimax excess risk** (Main Eq. (4) / SI Eq. (S23)):
   for every `ε > 0`, eventually as `p → 0⁺`,
   `a b / ((a + b) B) - ε ≤ inf_δ max_h (R_h(δ) - R_h*) / R_h*`,
   and hence `0 < a b / ((a + b) B) ≤ liminf_{p → 0⁺} inf_δ max_h (R_h(δ) - R_h*) / R_h*`. -/
theorem css_relative_risk_corollary {K : ℕ} (hK : 2 ≤ K)
    {vB : ℝ} (hvB_lo : cssLimitingThreshold C P < vB) (hvB_hi : vB < 1) :
    let a : ℝ := cssMult C P C.zeroClass
    let b : ℝ := (1 - vB) ^ C.halfDist *
      (((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * vB -
        (cssMult C P C.zeroClass : ℝ))
    let B : ℝ := (((K + 1) * Nat.choose n (C.halfDist + 1) : ℕ) : ℝ)
    0 < a ∧ 0 < b ∧ 0 < B ∧ 0 < a * b / ((a + b) * B) ∧
    (∀ ε > 0, ∀ᶠ p in 𝓝[>] (0 : ℝ),
      a * b / (a + b) - ε ≤ cssMinimaxAbsExcessRisk C P K p vB / p ^ (C.halfDist + 1)) ∧
    (∀ ε > 0, ∀ᶠ p in 𝓝[>] (0 : ℝ),
      a * b / ((a + b) * B) - ε ≤ cssMinimaxRelExcessRisk C P K p vB) ∧
    (a * b / (a + b) ≤
      Filter.liminf (fun p => cssMinimaxAbsExcessRisk C P K p vB / p ^ (C.halfDist + 1)) (𝓝[>] 0)) ∧
    (a * b / ((a + b) * B) ≤
      Filter.liminf (fun p => cssMinimaxRelExcessRisk C P K p vB) (𝓝[>] 0)) := by
  dsimp only
  let N0 : ℝ := cssMult C P C.zeroClass
  let N1 : ℝ := cssMult C P C.barLClass
  let a : ℝ := N0
  let b : ℝ := (1 - vB) ^ C.halfDist * ((N0 + N1) * vB - N0)
  let B : ℝ := (((K + 1) * Nat.choose n (C.halfDist + 1) : ℕ) : ℝ)
  have ha_pos : 0 < a := by
    dsimp only [a, N0]
    exact_mod_cast (by have := cssMult_zero_pos C P; omega : 0 < cssMult C P C.zeroClass)
  have hN1_pos : 0 < N1 := by
    dsimp only [N1]
    exact_mod_cast (by have := cssMult_barL_pos C P; omega : 0 < cssMult C P C.barLClass)
  have hNsum : 0 < N0 + N1 := add_pos ha_pos hN1_pos
  have hvStar_eq : (N0 + N1) * cssLimitingThreshold C P = N0 := by
    unfold cssLimitingThreshold; exact mul_div_cancel₀ _ (ne_of_gt hNsum)
  have hvB_pos : 0 < vB := lt_trans (cssLimitingThreshold_mem_Ioo C P).1 hvB_lo
  have h1mvB : 0 < 1 - vB := sub_pos.mpr hvB_hi
  have hb_pos : 0 < b := by
    dsimp only [b]
    have hlin : 0 < (N0 + N1) * vB - N0 := by
      have := mul_lt_mul_of_pos_left hvB_lo hNsum; linarith
    exact mul_pos (pow_pos h1mvB _) hlin
  have hB_pos : 0 < B := cssUnionConst_pos C K
  have hrel_pos : 0 < a * b / ((a + b) * B) := by positivity
  -- Explicit asymptotic lower-bound sequences `gALo p / p^(m+1) → a` and `gBLo p / p^(m+1) → b`!
  rcases cssWitnessMass_uniform_expansion C P hK with ⟨M, hMnn, hM⟩
  let gA_res : ℝ → ℝ := fun p => a * (1 - p) ^ (C.halfDist + 1) - (N1 + 2 * M) * p
  let gB_res : ℝ → ℝ := fun p => b - 2 * M * p
  let loAbs : ℝ → ℝ := fun p => (gA_res p * gB_res p) / (gA_res p + gB_res p)
  have hgA_lim : Tendsto gA_res (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous gA_res := by unfold gA_res; fun_prop
    simpa [gA_res] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hgB_lim : Tendsto gB_res (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous gB_res := by unfold gB_res; fun_prop
    simpa [gB_res] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hloAbs_lim : Tendsto loAbs (𝓝[>] 0) (𝓝 (a * b / (a + b))) :=
    (hgA_lim.mul hgB_lim).div (hgA_lim.add hgB_lim) (ne_of_gt (add_pos ha_pos hb_pos))
  have hloRel_lim : Tendsto (fun p => loAbs p / B) (𝓝[>] 0) (𝓝 (a * b / ((a + b) * B))) := by
    have h := hloAbs_lim.div_const B
    rw [div_div] at h
    exact h
  -- Eventually as `p → 0⁺`, `loAbs p ≤ cssMinimaxAbsExcessRisk / p^(m+1)` and `loAbs p / B ≤ cssMinimaxRelExcessRisk`!
  have hev_bounds : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      loAbs p ≤ cssMinimaxAbsExcessRisk C P K p vB / p ^ (C.halfDist + 1) ∧
      loAbs p / B ≤ cssMinimaxRelExcessRisk C P K p vB := by
    have hgA_pos_ev : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < gA_res p :=
      hgA_lim.eventually (lt_mem_nhds ha_pos)
    have hgB_pos_ev : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < gB_res p :=
      hgB_lim.eventually (lt_mem_nhds hb_pos)
    filter_upwards [hgA_pos_ev, hgB_pos_ev,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hgA_pos hgB_pos hp
    have hp0 : 0 < p := hp.1
    have hpK_lt : ((K : ℝ) + 1) * p < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hp.2; linarith
    have hpK : ((K : ℝ) + 1) * p ≤ 1 := le_of_lt hpK_lt
    have hp1 : p < 1 := by
      have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
      have h1 : p < ((K : ℝ) + 1) * p := by simpa using mul_lt_mul_of_pos_right hK1 hp0
      linarith
    have hp_m1_pos : 0 < p ^ (C.halfDist + 1) := pow_pos hp0 _
    have hp_eq : p ^ (C.halfDist + 2) = p ^ (C.halfDist + 1) * p := pow_succ _ _
    set WA := cssJointMass C P K p p
    set WB := cssJointMass C P K p vB
    set yw := witnessRecord P K
    -- Margin lower bounds on `yw` under `WA` and `WB`!
    have hexpA := hM p p (le_of_lt hp0) hpK (le_of_lt hp0) (le_of_lt hp1)
    have hexpB := hM p vB (le_of_lt hp0) hpK (le_of_lt hvB_pos) (le_of_lt hvB_hi)
    have hgapA : ∀ ℓ ≠ C.zeroClass,
        p ^ (C.halfDist + 1) * gA_res p ≤ maxClassMass WA yw - WA yw ℓ := by
      intro ℓ hℓ0
      have hle_max : WA yw C.zeroClass ≤ maxClassMass WA yw := le_maxClassMass WA yw C.zeroClass
      have hW0_lo : a * p ^ (C.halfDist + 1) * (1 - p) ^ (C.halfDist + 1) -
          M * p ^ (C.halfDist + 2) ≤ WA yw C.zeroClass := by
        have h := (abs_le.mp hexpA.1).1
        dsimp only [WA, yw]; rw [cssJointMass_witness]; dsimp only [a, N0]; linarith
      have hWℓ_hi : WA yw ℓ ≤ N1 * p ^ (C.halfDist + 2) + M * p ^ (C.halfDist + 2) := by
        dsimp only [WA, yw]; rw [cssJointMass_witness]
        by_cases hℓL : ℓ = C.barLClass
        · subst hℓL
          have h := (abs_le.mp hexpA.2.1).2
          have h1mp : (1 - p) ^ C.halfDist ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have hmul : N1 * p ^ (C.halfDist + 1) * p * (1 - p) ^ C.halfDist ≤
              N1 * p ^ (C.halfDist + 1) * p := by
            simpa using mul_le_mul_of_nonneg_left h1mp
              (show 0 ≤ N1 * p ^ (C.halfDist + 1) * p by positivity)
          have hassoc : N1 * p ^ (C.halfDist + 1) * p = N1 * (p ^ (C.halfDist + 1) * p) := by ring
          dsimp only [N1] at hmul hassoc ⊢
          rw [hp_eq] at h ⊢; linarith
        · have h := (hexpA.2.2 ℓ hℓ0 hℓL).2
          have hnn : 0 ≤ N1 * p ^ (C.halfDist + 2) := by positivity
          linarith
      dsimp only [gA_res]
      rw [hp_eq] at hW0_lo hWℓ_hi
      linarith
    have hgapB : p ^ (C.halfDist + 1) * gB_res p ≤ maxClassMass WB yw - WB yw C.zeroClass := by
      have hle_max : WB yw C.barLClass ≤ maxClassMass WB yw := le_maxClassMass WB yw C.barLClass
      have hWL_lo : N1 * p ^ (C.halfDist + 1) * vB * (1 - vB) ^ C.halfDist -
          M * p ^ (C.halfDist + 2) ≤ WB yw C.barLClass := by
        have h := (abs_le.mp hexpB.2.1).1
        dsimp only [WB, yw]; rw [cssJointMass_witness]; dsimp only [N1]; linarith
      have hW0_hi : WB yw C.zeroClass ≤
          N0 * p ^ (C.halfDist + 1) * (1 - vB) ^ (C.halfDist + 1) + M * p ^ (C.halfDist + 2) := by
        have h := (abs_le.mp hexpB.1).2
        dsimp only [WB, yw]; rw [cssJointMass_witness]; dsimp only [N0]; linarith
      have hdiff_id : N1 * p ^ (C.halfDist + 1) * vB * (1 - vB) ^ C.halfDist -
          N0 * p ^ (C.halfDist + 1) * (1 - vB) ^ (C.halfDist + 1) =
          p ^ (C.halfDist + 1) * b := by
        dsimp only [b]; rw [pow_succ]; ring
      dsimp only [gB_res]
      rw [hp_eq] at hWL_lo hW0_hi
      linarith
    -- For ANY common randomized decoder `δ`, prove `p^(m+1) * loAbs p ≤ cssMaxAbsExcessRisk δ`!
    have hpoint : ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
        p ^ (C.halfDist + 1) * loAbs p ≤ cssMaxAbsExcessRisk C P K p vB δ := by
      intro δ
      let t : ℝ := 1 - δ.prob yw C.zeroClass
      have hsum_non0 : ∑ ℓ ∈ Finset.univ.filter (· ≠ C.zeroClass), δ.prob yw ℓ = t := by
        have hs := δ.sum_one yw
        have hsplit : (Finset.univ : Finset C.LogicalClass) =
            insert C.zeroClass (Finset.univ.filter (· ≠ C.zeroClass)) := by
          ext ℓ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            true_iff]; exact eq_or_ne ℓ C.zeroClass
        have hnot : C.zeroClass ∉ Finset.univ.filter (· ≠ C.zeroClass) := by simp
        rw [hsplit, Finset.sum_insert hnot] at hs
        dsimp only [t]; linarith
      have hA_ex : (p ^ (C.halfDist + 1) * gA_res p) * t ≤ risk WA δ - bayesRisk WA := by
        have h1 : recordExcessRisk WA δ yw ≤ risk WA δ - bayesRisk WA := by
          have := sum_recordExcessRisk_subset_le WA δ {yw}
          simpa using this
        have h2 : (p ^ (C.halfDist + 1) * gA_res p) * t ≤ recordExcessRisk WA δ yw := by
          rw [← hsum_non0, Finset.mul_sum]
          have hsub_le : ∑ ℓ ∈ Finset.univ.filter (· ≠ C.zeroClass),
                (p ^ (C.halfDist + 1) * gA_res p) * δ.prob yw ℓ ≤
              ∑ ℓ ∈ Finset.univ.filter (· ≠ C.zeroClass),
                (maxClassMass WA yw - WA yw ℓ) * δ.prob yw ℓ :=
            Finset.sum_le_sum fun ℓ hℓ =>
              mul_le_mul_of_nonneg_right (hgapA ℓ (Finset.mem_filter.mp hℓ).2) (δ.nonneg yw ℓ)
          have hfilt_le : ∑ ℓ ∈ Finset.univ.filter (· ≠ C.zeroClass),
                (maxClassMass WA yw - WA yw ℓ) * δ.prob yw ℓ ≤
              recordExcessRisk WA δ yw :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ℓ _ _ =>
              mul_nonneg (sub_nonneg.mpr (le_maxClassMass WA yw ℓ)) (δ.nonneg yw ℓ)
          exact le_trans hsub_le hfilt_le
        exact le_trans h2 h1
      have hB_ex : (p ^ (C.halfDist + 1) * gB_res p) * (1 - t) ≤ risk WB δ - bayesRisk WB := by
        have h1 : recordExcessRisk WB δ yw ≤ risk WB δ - bayesRisk WB := by
          have := sum_recordExcessRisk_subset_le WB δ {yw}
          simpa using this
        have h1mt : 1 - t = δ.prob yw C.zeroClass := by dsimp only [t]; ring
        have h2 : (p ^ (C.halfDist + 1) * gB_res p) * (1 - t) ≤ recordExcessRisk WB δ yw := by
          rw [h1mt]
          exact le_trans (mul_le_mul_of_nonneg_right hgapB (δ.nonneg yw C.zeroClass))
            (Finset.single_le_sum
              (fun ℓ _ => mul_nonneg (sub_nonneg.mpr (le_maxClassMass WB yw ℓ)) (δ.nonneg yw ℓ))
              (Finset.mem_univ C.zeroClass))
        exact le_trans h2 h1
      have hα_pos : 0 < p ^ (C.halfDist + 1) * gA_res p := mul_pos hp_m1_pos hgA_pos
      have hβ_pos : 0 < p ^ (C.halfDist + 1) * gB_res p := mul_pos hp_m1_pos hgB_pos
      have htrade := max_linear_tradeoff_ge (t := t) hα_pos hβ_pos
      have heq_lo : (p ^ (C.halfDist + 1) * gA_res p) * (p ^ (C.halfDist + 1) * gB_res p) /
          (p ^ (C.halfDist + 1) * gA_res p + p ^ (C.halfDist + 1) * gB_res p) =
          p ^ (C.halfDist + 1) * loAbs p := by
        dsimp only [loAbs]
        have hne1 : gA_res p + gB_res p ≠ 0 := ne_of_gt (add_pos hgA_pos hgB_pos)
        have hne2 : p ^ (C.halfDist + 1) * gA_res p + p ^ (C.halfDist + 1) * gB_res p ≠ 0 :=
          ne_of_gt (add_pos hα_pos hβ_pos)
        rw [← mul_div_assoc, div_eq_div_iff hne2 hne1]; ring
      rw [heq_lo] at htrade
      exact le_trans htrade (max_le_max hA_ex hB_ex)
    -- Positivity and union-bound upper bounds on `bayesRisk WA` and `bayesRisk WB`!
    have hRA_pos : 0 < bayesRisk WA := css_bayesRisk_pos C P hK hp0 hpK_lt hp0 hp1
    have hRB_pos : 0 < bayesRisk WB := css_bayesRisk_pos C P hK hp0 hpK_lt hvB_pos hvB_hi
    have hRA_le : bayesRisk WA ≤ B * p ^ (C.halfDist + 1) :=
      css_bayesRisk_le_union C P hK (le_of_lt hp0) hpK (le_of_lt hp0) (le_of_lt hp1)
    have hRB_le : bayesRisk WB ≤ B * p ^ (C.halfDist + 1) :=
      css_bayesRisk_le_union C P hK (le_of_lt hp0) hpK (le_of_lt hvB_pos) (le_of_lt hvB_hi)
    -- Construct any witness decoder so `Set.range` is nonempty!
    let δ0 : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass :=
      deterministicDecoder (fun _ => C.zeroClass)
    constructor
    · rw [le_div_iff₀ hp_m1_pos, mul_comm]
      unfold cssMinimaxAbsExcessRisk
      refine le_csInf ⟨cssMaxAbsExcessRisk C P K p vB δ0, ⟨δ0, rfl⟩⟩ ?_
      rintro _ ⟨δ, rfl⟩
      exact hpoint δ
    · unfold cssMinimaxRelExcessRisk
      refine le_csInf ⟨cssMaxRelExcessRisk C P K p vB δ0, ⟨δ0, rfl⟩⟩ ?_
      rintro _ ⟨δ, rfl⟩
      have hden_pos : 0 < B * p ^ (C.halfDist + 1) := mul_pos hB_pos hp_m1_pos
      have hA_div : (risk WA δ - bayesRisk WA) / (B * p ^ (C.halfDist + 1)) ≤
          (risk WA δ - bayesRisk WA) / bayesRisk WA :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (bayesRisk_le_risk WA δ)) hRA_pos hRA_le
      have hB_div : (risk WB δ - bayesRisk WB) / (B * p ^ (C.halfDist + 1)) ≤
          (risk WB δ - bayesRisk WB) / bayesRisk WB :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (bayesRisk_le_risk WB δ)) hRB_pos hRB_le
      have hmax_div : cssMaxAbsExcessRisk C P K p vB δ / (B * p ^ (C.halfDist + 1)) ≤
          cssMaxRelExcessRisk C P K p vB δ := by
        unfold cssMaxAbsExcessRisk cssMaxRelExcessRisk
        rw [div_le_iff₀ hden_pos]
        exact max_le
          ((div_le_iff₀ hden_pos).mp (le_trans hA_div (le_max_left _ _)))
          ((div_le_iff₀ hden_pos).mp (le_trans hB_div (le_max_right _ _)))
      have hlo_eq : loAbs p / B = (p ^ (C.halfDist + 1) * loAbs p) / (B * p ^ (C.halfDist + 1)) := by
        rw [div_eq_div_iff (ne_of_gt hB_pos) (ne_of_gt hden_pos)]; ring
      rw [hlo_eq]
      exact le_trans (div_le_div_of_nonneg_right (hpoint δ) (le_of_lt hden_pos)) hmax_div
  -- Deduce both the `ε`-eventually bounds and the `Filter.liminf` bounds!
  have habs_eps : ∀ ε > 0, ∀ᶠ p in 𝓝[>] (0 : ℝ),
      a * b / (a + b) - ε ≤ cssMinimaxAbsExcessRisk C P K p vB / p ^ (C.halfDist + 1) := by
    intro ε hε
    have hlo_ev : ∀ᶠ p in 𝓝[>] (0 : ℝ), a * b / (a + b) - ε ≤ loAbs p :=
      hloAbs_lim.eventually (le_mem_nhds (by linarith : a * b / (a + b) - ε < a * b / (a + b)))
    filter_upwards [hlo_ev, hev_bounds] with p h1 h2 using le_trans h1 h2.1
  have hrel_eps : ∀ ε > 0, ∀ᶠ p in 𝓝[>] (0 : ℝ),
      a * b / ((a + b) * B) - ε ≤ cssMinimaxRelExcessRisk C P K p vB := by
    intro ε hε
    have hlo_ev : ∀ᶠ p in 𝓝[>] (0 : ℝ), a * b / ((a + b) * B) - ε ≤ loAbs p / B :=
      hloRel_lim.eventually (le_mem_nhds (by linarith : a * b / ((a + b) * B) - ε < a * b / ((a + b) * B)))
    filter_upwards [hlo_ev, hev_bounds] with p h1 h2 using le_trans h1 h2.2
  -- Coboundedness of `cssMinimaxAbsExcessRisk / p^(m+1)` via the per-round MW decoder `δ_MW`
  -- (`R_h(δ_MW) - R_h* ≤ R_h(δ_MW) ≤ B p^(m+1)`).
  have hcob_abs : Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun p => cssMinimaxAbsExcessRisk C P K p vB / p ^ (C.halfDist + 1)) := by
    refine Filter.isCoboundedUnder_ge_of_eventually_le (𝓝[>] (0 : ℝ)) (x := B) ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hp
    have hp0 : 0 < p := hp.1
    have hpK_lt : ((K : ℝ) + 1) * p < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hp.2; linarith
    have hpK : ((K : ℝ) + 1) * p ≤ 1 := le_of_lt hpK_lt
    have hp1 : p < 1 := by
      have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
      have h1 : p < ((K : ℝ) + 1) * p := by simpa using mul_lt_mul_of_pos_right hK1 hp0
      linarith
    have hp_m1_pos : 0 < p ^ (C.halfDist + 1) := pow_pos hp0 _
    have hbdd : BddBelow (Set.range (cssMaxAbsExcessRisk C P K p vB)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨δ, rfl⟩
      exact le_trans (sub_nonneg.mpr (bayesRisk_le_risk _ δ)) (le_max_left _ _)
    let δMW := deterministicDecoder (mwDecoderFun C P K)
    have hle_mw : cssMinimaxAbsExcessRisk C P K p vB ≤ cssMaxAbsExcessRisk C P K p vB δMW :=
      csInf_le hbdd ⟨δMW, rfl⟩
    have hmw_le : ∀ v, 0 ≤ v → v ≤ 1 →
        risk (cssJointMass C P K p v) δMW - bayesRisk (cssJointMass C P K p v) ≤
          B * p ^ (C.halfDist + 1) := by
      intro v hv0 hv1
      have hRB_nn : 0 ≤ bayesRisk (cssJointMass C P K p v) :=
        bayesRisk_nonneg (cssJointMass_nonneg C P hK (le_of_lt hp0) hpK hv0 hv1)
      have hRMW_le : risk (cssJointMass C P K p v) δMW ≤ B * p ^ (C.halfDist + 1) :=
        css_risk_mwDecoder_le_union C P hK (le_of_lt hp0) hpK hv0 hv1
      linarith
    rw [div_le_iff₀ hp_m1_pos]
    exact le_trans hle_mw (max_le (hmw_le p (le_of_lt hp0) (le_of_lt hp1))
      (hmw_le vB (le_of_lt hvB_pos) (le_of_lt hvB_hi)))
  -- Coboundedness of `cssMinimaxRelExcessRisk`: using the single-round witness `(P.S₁, P.S₂ ∪ P.R)`
  -- to bound `R_h* ≥ c_low * p^(m+1)` from below and `δ_MW` to bound `R_h(δ_MW) ≤ B * p^(m+1)` from above.
  have hcob_rel : Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun p => cssMinimaxRelExcessRisk C P K p vB) := by
    -- Witness record `y_single` with syndrome `C.syndrome P.S₁` in round 0 and `0` in rounds `1..K`:
    -- supported by `Z₀` (`P.S₁` in round 0, weight `m`) and `Z₁` (`P.S₂ ∪ P.R` in round 0, weight `m + 1`),
    -- in distinct logical classes (their `symmDiff` is `C.minLogical ∉ C.stabX`)!
    let Z₀ : Fin n → Fin (K + 1) → Bool := fun q t => if t = 0 then decide (q ∈ P.S₁) else false
    let Z₁ : Fin n → Fin (K + 1) → Bool := fun q t => if t = 0 then decide (q ∈ P.S₂ ∪ P.R) else false
    have hZ0_supp : roundSupp Z₀ 0 = P.S₁ ∧ ∀ t : Fin (K + 1), t ≠ 0 → roundSupp Z₀ t = ∅ := by
      refine ⟨by ext q; simp [roundSupp, Z₀], fun t ht => by ext q; simp [roundSupp, Z₀, ht]⟩
    have hZ1_supp : roundSupp Z₁ 0 = P.S₂ ∪ P.R ∧ ∀ t : Fin (K + 1), t ≠ 0 → roundSupp Z₁ t = ∅ := by
      refine ⟨by ext q; simp [roundSupp, Z₁], fun t ht => by ext q; simp [roundSupp, Z₁, ht]⟩
    have hdisj_1_2R : Disjoint P.S₁ (P.S₂ ∪ P.R) :=
      Finset.disjoint_union_right.mpr ⟨P.disj_12, P.disj_1R⟩
    have hsym_eq : symmDiff P.S₁ (P.S₂ ∪ P.R) = C.minLogical := by
      rw [symmDiff_eq_union_of_disjoint hdisj_1_2R, ← Finset.union_assoc, P.union_eq]
    have hrec_eq : cssSyndromeRecord C Z₀ = cssSyndromeRecord C Z₁ := by
      funext t
      by_cases ht0 : t = 0
      · subst ht0
        simp only [cssSyndromeRecord, hZ0_supp.1, hZ1_supp.1]
        exact (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr (by rw [hsym_eq]; exact C.minLogical_inKer)
      · simp only [cssSyndromeRecord, hZ0_supp.2 t ht0, hZ1_supp.2 t ht0]
    set yS := cssSyndromeRecord C Z₀
    have hterm0 : terminalErr Z₀ = P.S₁ := by
      unfold terminalErr
      have hu : (Finset.univ : Finset (Fin (K + 1))) = insert 0 (Finset.univ.erase 0) :=
        (Finset.insert_erase (Finset.mem_univ 0)).symm
      rw [hu, totalSymmDiff_insert (Finset.notMem_erase 0 _), hZ0_supp.1]
      have hrest : totalSymmDiff (Finset.univ.erase 0) (roundSupp Z₀) = ∅ := by
        ext q; simp only [totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        have hf : (Finset.univ.erase 0).filter (fun t => q ∈ roundSupp Z₀ t) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.notMem_empty, iff_false, not_and]
          intro ht0; rw [hZ0_supp.2 t ht0]; exact Finset.notMem_empty q
        rw [hf]; simp
      rw [hrest, symmDiff_empty_right]
    have hterm1 : terminalErr Z₁ = P.S₂ ∪ P.R := by
      unfold terminalErr
      have hu : (Finset.univ : Finset (Fin (K + 1))) = insert 0 (Finset.univ.erase 0) :=
        (Finset.insert_erase (Finset.mem_univ 0)).symm
      rw [hu, totalSymmDiff_insert (Finset.notMem_erase 0 _), hZ1_supp.1]
      have hrest : totalSymmDiff (Finset.univ.erase 0) (roundSupp Z₁) = ∅ := by
        ext q; simp only [totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        have hf : (Finset.univ.erase 0).filter (fun t => q ∈ roundSupp Z₁ t) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.notMem_empty, iff_false, not_and]
          intro ht0; rw [hZ1_supp.2 t ht0]; exact Finset.notMem_empty q
        rw [hf]; simp
      rw [hrest, symmDiff_empty_right]
    have hker0 : C.inKer (symmDiff (terminalErr Z₀) (cssRefCorr C P K yS)) :=
      cssRefCorr_compat C P hK rfl
    have hker1 : C.inKer (symmDiff (terminalErr Z₁) (cssRefCorr C P K yS)) :=
      cssRefCorr_compat C P hK hrec_eq.symm
    let ℓ₀ : C.LogicalClass := C.classOf _ hker0
    let ℓ₁ : C.LogicalClass := C.classOf _ hker1
    have hℓne : ℓ₀ ≠ ℓ₁ := by
      intro heq
      have hst := (C.classOf_eq_iff hker0 hker1).mp heq
      have hcan : symmDiff (symmDiff (terminalErr Z₀) (cssRefCorr C P K yS))
          (symmDiff (terminalErr Z₁) (cssRefCorr C P K yS)) = C.minLogical := by
        rw [symmDiff_assoc, symmDiff_comm (cssRefCorr C P K yS), symmDiff_symmDiff_cancel_right,
          hterm0, hterm1, hsym_eq]
      rw [hcan] at hst
      exact C.minLogical_not_mem_stabX hst
    -- Exact dead-time probabilities of `Z₀` and `Z₁`!
    have hZ0_adm : isCSSDeadTimeTraj Z₀ := by
      intro q
      by_cases hq : q ∈ P.S₁
      · right; left
        have hs : wordSupport (Z₀ q) = {0} := by
          ext t; by_cases ht : t = 0 <;> simp [wordSupport, Z₀, ht, hq]
        rw [hs, Finset.card_singleton]
      · left; ext t; by_cases ht : t = 0 <;> simp [wordSupport, Z₀, ht, hq]
    have hZ1_adm : isCSSDeadTimeTraj Z₁ := by
      intro q
      by_cases hq : q ∈ P.S₂ ∪ P.R
      · right; left
        have hs : wordSupport (Z₁ q) = {0} := by
          ext t
          by_cases ht : t = 0
          · subst ht; simp only [wordSupport, Z₁, Finset.mem_filter, Finset.mem_univ, true_and,
              ↓reduceIte, decide_eq_true_eq, Finset.mem_singleton, iff_true]; exact hq
          · simp [wordSupport, Z₁, ht]
        rw [hs, Finset.card_singleton]
      · left
        ext t
        by_cases ht : t = 0
        · subst ht; simp only [wordSupport, Z₁, Finset.mem_filter, Finset.mem_univ, true_and,
            ↓reduceIte, decide_eq_true_eq, Finset.notMem_empty, iff_false]; exact hq
        · simp [wordSupport, Z₁, ht]
    have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hZ0_prob : ∀ p v : ℝ, multiWordProb p (cssDeadTimeRet K v) Z₀ =
        p ^ C.halfDist * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - C.halfDist) * (1 - v) ^ C.halfDist := by
      intro p v
      have hex := (multiWordProb_cssDeadTime_exact hK p v hZ0_adm).2.2.2
      have hB : roundSupp Z₀ (Fin.last K) = ∅ := hZ0_supp.2 (Fin.last K) h0ne.symm
      have hint : ∑ t ∈ interiorRounds K, (roundSupp Z₀ t).card = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [hZ0_supp.2 t (Finset.mem_filter.mp ht).2.1, Finset.card_empty]
      rw [hex, hZ0_supp.1, hB, hint, Finset.union_empty, add_zero, symmDiff_empty_right,
        Finset.inter_empty, Finset.card_empty, pow_zero, mul_one, P.card_S₁]
    have hZ1_prob : ∀ p v : ℝ, multiWordProb p (cssDeadTimeRet K v) Z₁ =
        p ^ (C.halfDist + 1) * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) *
          (1 - v) ^ (C.halfDist + 1) := by
      intro p v
      have hex := (multiWordProb_cssDeadTime_exact hK p v hZ1_adm).2.2.2
      have hB : roundSupp Z₁ (Fin.last K) = ∅ := hZ1_supp.2 (Fin.last K) h0ne.symm
      have hint : ∑ t ∈ interiorRounds K, (roundSupp Z₁ t).card = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [hZ1_supp.2 t (Finset.mem_filter.mp ht).2.1, Finset.card_empty]
      have hc : (P.S₂ ∪ P.R).card = C.halfDist + 1 := by
        rw [Finset.card_union_of_disjoint P.disj_2R, P.card_S₂, P.card_R]; omega
      rw [hex, hZ1_supp.1, hB, hint, Finset.union_empty, add_zero, symmDiff_empty_right,
        Finset.inter_empty, Finset.card_empty, pow_zero, mul_one, hc]
    -- Constant upper bound `U = B / c_low` where `c_low = (1/2)^n * (1 - vB)^(m+1)`!
    let c_low : ℝ := (1 / 2 : ℝ) ^ n * (1 - vB) ^ (C.halfDist + 1)
    have hc_low_pos : 0 < c_low := by dsimp only [c_low]; positivity
    refine Filter.isCoboundedUnder_ge_of_eventually_le (𝓝[>] (0 : ℝ)) (x := B / c_low) ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / (2 * ((K : ℝ) + 1))) vB)] with p hp
    have hp0 : 0 < p := hp.1
    have hpK2 : ((K : ℝ) + 1) * p ≤ 1 / 2 := by
      have h1 : p < 1 / (2 * ((K : ℝ) + 1)) := lt_of_lt_of_le hp.2 (min_le_left _ _)
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))).mp h1; linarith
    have hp_lt_vB : p < vB := lt_of_lt_of_le hp.2 (min_le_right _ _)
    have hp1 : p < 1 := lt_trans hp_lt_vB hvB_hi
    have hp_m1_pos : 0 < p ^ (C.halfDist + 1) := pow_pos hp0 _
    -- Show `c_low * p^(m+1) ≤ bayesRisk (cssJointMass C P K p v)` for any `v ∈ [0, vB]`.
    have hRB_ge : ∀ v : ℝ, 0 ≤ v → v ≤ vB →
        c_low * p ^ (C.halfDist + 1) ≤ bayesRisk (cssJointMass C P K p v) := by
      intro v hv0 hvle
      have hv1 : v ≤ 1 := le_trans hvle (le_of_lt hvB_hi)
      have ha_ge : 1 / 2 ≤ 1 - ((K : ℝ) + 1) * p + p * v := by
        have : 0 ≤ p * v := mul_nonneg (le_of_lt hp0) hv0; linarith
      have ha_le1 : 1 - ((K : ℝ) + 1) * p + p * v ≤ 1 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        nlinarith
      have h1mv_ge : 1 - vB ≤ 1 - v := by linarith
      have hW0_ge : c_low * p ^ (C.halfDist + 1) ≤ cssJointMass C P K p v yS ℓ₀ := by
        have hmem0 : Z₀ ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            cssSyndromeRecord C Z = yS ∧ cssTrajClass C (cssRefCorr C P K yS) Z = some ℓ₀) := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, rfl, ?_⟩
          unfold cssTrajClass; rw [dif_pos hker0]
        have hle := Finset.single_le_sum (f := fun Z => multiWordProb p (cssDeadTimeRet K v) Z)
          (fun Z _ => multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp0) (by linarith) hv0 hv1 Z) hmem0
        dsimp only at hle
        rw [hZ0_prob] at hle
        refine le_trans ?_ hle
        have hpow_p : p ^ (C.halfDist + 1) ≤ p ^ C.halfDist :=
          pow_le_pow_of_le_one (le_of_lt hp0) (le_of_lt hp1) (Nat.le_succ _)
        have hpow_a : (1 / 2 : ℝ) ^ n ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - C.halfDist) := by
          calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n - C.halfDist) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le n _)
            _ ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - C.halfDist) :=
                pow_le_pow_left₀ (by norm_num) ha_ge _
        have hpow_v : (1 - vB) ^ (C.halfDist + 1) ≤ (1 - v) ^ C.halfDist := by
          calc (1 - vB) ^ (C.halfDist + 1) ≤ (1 - vB) ^ C.halfDist :=
                pow_le_pow_of_le_one (le_of_lt h1mvB) (by linarith) (Nat.le_succ _)
            _ ≤ (1 - v) ^ C.halfDist := pow_le_pow_left₀ (le_of_lt h1mvB) h1mv_ge _
        dsimp only [c_low]
        calc (1 / 2 : ℝ) ^ n * (1 - vB) ^ (C.halfDist + 1) * p ^ (C.halfDist + 1)
            = p ^ (C.halfDist + 1) * (1 / 2 : ℝ) ^ n * (1 - vB) ^ (C.halfDist + 1) := by ring
          _ ≤ p ^ C.halfDist * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - C.halfDist) *
              (1 - v) ^ C.halfDist := by
              have h12 : p ^ (C.halfDist + 1) * (1 / 2 : ℝ) ^ n ≤
                  p ^ C.halfDist * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - C.halfDist) :=
                mul_le_mul hpow_p hpow_a (by positivity) (pow_nonneg (le_of_lt hp0) _)
              exact mul_le_mul h12 hpow_v (by positivity) (by positivity)
      have hW1_ge : c_low * p ^ (C.halfDist + 1) ≤ cssJointMass C P K p v yS ℓ₁ := by
        have hmem1 : Z₁ ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            cssSyndromeRecord C Z = yS ∧ cssTrajClass C (cssRefCorr C P K yS) Z = some ℓ₁) := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hrec_eq.symm, ?_⟩
          unfold cssTrajClass; rw [dif_pos hker1]
        have hle := Finset.single_le_sum (f := fun Z => multiWordProb p (cssDeadTimeRet K v) Z)
          (fun Z _ => multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp0) (by linarith) hv0 hv1 Z) hmem1
        dsimp only at hle
        rw [hZ1_prob] at hle
        refine le_trans ?_ hle
        have hpow_a : (1 / 2 : ℝ) ^ n ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) := by
          calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n - (C.halfDist + 1)) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le n _)
            _ ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) :=
                pow_le_pow_left₀ (by norm_num) ha_ge _
        have hpow_v : (1 - vB) ^ (C.halfDist + 1) ≤ (1 - v) ^ (C.halfDist + 1) :=
          pow_le_pow_left₀ (le_of_lt h1mvB) h1mv_ge _
        dsimp only [c_low]
        calc (1 / 2 : ℝ) ^ n * (1 - vB) ^ (C.halfDist + 1) * p ^ (C.halfDist + 1)
            = p ^ (C.halfDist + 1) * (1 / 2 : ℝ) ^ n * (1 - vB) ^ (C.halfDist + 1) := by ring
          _ ≤ p ^ (C.halfDist + 1) * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) *
              (1 - v) ^ (C.halfDist + 1) := by
              have h12 : p ^ (C.halfDist + 1) * (1 / 2 : ℝ) ^ n ≤
                  p ^ (C.halfDist + 1) * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) :=
                mul_le_mul_of_nonneg_left hpow_a (le_of_lt hp_m1_pos)
              exact mul_le_mul h12 hpow_v (by positivity) (by positivity)
      -- For any record `yS` with `W yS ℓ₀ ≥ L` and `W yS ℓ₁ ≥ L` (`ℓ₀ ≠ ℓ₁`), `bayesRisk W ≥ L`!
      have hrec_ge : c_low * p ^ (C.halfDist + 1) ≤
          (∑ ℓ : C.LogicalClass, cssJointMass C P K p v yS ℓ) - maxClassMass (cssJointMass C P K p v) yS := by
        obtain ⟨ℓm, _, hℓm⟩ := Finset.exists_max_image (Finset.univ : Finset C.LogicalClass)
          (fun ℓ => cssJointMass C P K p v yS ℓ) Finset.univ_nonempty
        have hmax_eq : maxClassMass (cssJointMass C P K p v) yS = cssJointMass C P K p v yS ℓm := by
          apply le_antisymm
          · unfold maxClassMass
            exact Finset.sup'_le _ _ fun ℓ _ => hℓm ℓ (Finset.mem_univ ℓ)
          · exact le_maxClassMass _ _ ℓm
        rw [hmax_eq]
        have hpair : ∃ ℓ' : C.LogicalClass, ℓ' ≠ ℓm ∧
            c_low * p ^ (C.halfDist + 1) ≤ cssJointMass C P K p v yS ℓ' := by
          by_cases h0m : ℓ₀ = ℓm
          · exact ⟨ℓ₁, h0m ▸ hℓne.symm, hW1_ge⟩
          · exact ⟨ℓ₀, h0m, hW0_ge⟩
        rcases hpair with ⟨ℓ', hℓ'ne, hW'⟩
        have h2sum : cssJointMass C P K p v yS ℓm + cssJointMass C P K p v yS ℓ' ≤
            ∑ ℓ : C.LogicalClass, cssJointMass C P K p v yS ℓ := by
          rw [← Finset.sum_pair hℓ'ne.symm]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ℓ _ _ =>
            cssJointMass_nonneg C P hK (le_of_lt hp0) (by linarith) hv0 hv1 yS ℓ
        linarith
      unfold bayesRisk
      exact le_trans hrec_ge (Finset.single_le_sum
        (f := fun y => (∑ ℓ : C.LogicalClass, cssJointMass C P K p v y ℓ) -
          maxClassMass (cssJointMass C P K p v) y)
        (fun y _ => sub_nonneg.mpr (by
          obtain ⟨ℓm, _, hℓm⟩ := Finset.exists_max_image (Finset.univ : Finset C.LogicalClass)
            (fun ℓ => cssJointMass C P K p v y ℓ) Finset.univ_nonempty
          have hmax_eq : maxClassMass (cssJointMass C P K p v) y = cssJointMass C P K p v y ℓm := by
            apply le_antisymm
            · unfold maxClassMass; exact Finset.sup'_le _ _ fun ℓ _ => hℓm ℓ (Finset.mem_univ ℓ)
            · exact le_maxClassMass _ _ ℓm
          rw [hmax_eq]
          exact Finset.single_le_sum (fun ℓ _ =>
            cssJointMass_nonneg C P hK (le_of_lt hp0) (by linarith) hv0 hv1 y ℓ) (Finset.mem_univ ℓm)))
        (Finset.mem_univ yS))
    -- Now bound `cssMinimaxRelExcessRisk ≤ cssMaxRelExcessRisk δMW ≤ B / c_low`!
    have hRA_pos : 0 < bayesRisk (cssJointMass C P K p p) :=
      css_bayesRisk_pos C P hK hp0 (by linarith) hp0 hp1
    have hRB_pos : 0 < bayesRisk (cssJointMass C P K p vB) :=
      css_bayesRisk_pos C P hK hp0 (by linarith) hvB_pos hvB_hi
    have hbdd : BddBelow (Set.range (cssMaxRelExcessRisk C P K p vB)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨δ, rfl⟩
      exact le_trans (div_nonneg (sub_nonneg.mpr (bayesRisk_le_risk _ δ)) (le_of_lt hRA_pos))
        (le_max_left _ _)
    let δMW := deterministicDecoder (mwDecoderFun C P K)
    have hle_mw : cssMinimaxRelExcessRisk C P K p vB ≤ cssMaxRelExcessRisk C P K p vB δMW :=
      csInf_le hbdd ⟨δMW, rfl⟩
    have hmw_rel : ∀ v : ℝ, 0 ≤ v → v ≤ vB → 0 < bayesRisk (cssJointMass C P K p v) →
        (risk (cssJointMass C P K p v) δMW - bayesRisk (cssJointMass C P K p v)) /
          bayesRisk (cssJointMass C P K p v) ≤ B / c_low := by
      intro v hv0 hvle hRpos
      have hv1 : v ≤ 1 := le_trans hvle (le_of_lt hvB_hi)
      have hnum_le : risk (cssJointMass C P K p v) δMW - bayesRisk (cssJointMass C P K p v) ≤
          B * p ^ (C.halfDist + 1) := by
        have hR_nn : 0 ≤ bayesRisk (cssJointMass C P K p v) := le_of_lt hRpos
        have hRMW : risk (cssJointMass C P K p v) δMW ≤ B * p ^ (C.halfDist + 1) :=
          css_risk_mwDecoder_le_union C P hK (le_of_lt hp0) (by linarith) hv0 hv1
        linarith
      have hden_ge := hRB_ge v hv0 hvle
      calc (risk (cssJointMass C P K p v) δMW - bayesRisk (cssJointMass C P K p v)) /
            bayesRisk (cssJointMass C P K p v)
          ≤ (B * p ^ (C.halfDist + 1)) / (c_low * p ^ (C.halfDist + 1)) :=
            div_le_div₀ (by positivity) hnum_le (mul_pos hc_low_pos hp_m1_pos) hden_ge
        _ = B / c_low := mul_div_mul_right B c_low (ne_of_gt hp_m1_pos)
    exact le_trans hle_mw (max_le (hmw_rel p (le_of_lt hp0) (le_of_lt hp_lt_vB) hRA_pos)
      (hmw_rel vB (le_of_lt hvB_pos) le_rfl hRB_pos))
  refine ⟨ha_pos, hb_pos, hB_pos, hrel_pos, habs_eps, hrel_eps, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hle := Filter.le_liminf_of_le hcob_abs (habs_eps ε hε)
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hle := Filter.le_liminf_of_le hcob_rel (hrel_eps ε hε)
    linarith

/-- **Full end-to-end Corollary S2 & Main Eq. (4) on genuine `K`-round indistinguishable
`WaitingTimeLaw`s**: explicitly constructs stationary renewal families `lawA(p), lawB(p)`
(`v_A = p`, `v_B ∈ (v_*, 1)`) for every `p ∈ (0, 1/(K+1))` with identical `K`-round `n`-qubit
fault and CSS syndrome distributions, exact `min_δ` attainment, and strictly positive
`liminf_{p → 0⁺}` absolute (SI Eq. (S22)) and relative (Main Eq. (4) / SI Eq. (S23)) minimax
excess risk lower bounds computed directly from `cssJointMassOfLaw`. -/
theorem css_relative_risk_waitingTimeLaws {K : ℕ} (hK : 2 ≤ K)
    {vB : ℝ} (hvB_lo : cssLimitingThreshold C P < vB) (hvB_hi : vB < 1) :
    let a : ℝ := cssMult C P C.zeroClass
    let b : ℝ := (1 - vB) ^ C.halfDist *
      (((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * vB -
        (cssMult C P C.zeroClass : ℝ))
    let B : ℝ := (((K + 1) * Nat.choose n (C.halfDist + 1) : ℕ) : ℝ)
    ∃ (lawA lawB : ℝ → WaitingTimeLaw),
      (∀ p : ℝ, 0 < p → p < 1 / ((K : ℝ) + 1) →
        (lawA p).rate = p ∧ (lawB p).rate = p ∧
        (∀ k, 1 ≤ k → k < K → returnProb (lawA p).pmf k = 0 ∧ returnProb (lawB p).pmf k = 0) ∧
        returnProb (lawA p).pmf K = p ∧ returnProb (lawB p).pmf K = vB ∧
        (∀ Z : Fin n → Fin K → Bool,
          multiWordProb (lawA p).rate (returnProb (lawA p).pmf) Z =
          multiWordProb (lawB p).rate (returnProb (lawB p).pmf) Z) ∧
        (∀ y : Fin K → Fin r → Bool,
          cssSyndromeDistOfLaw C (lawA p) y = cssSyndromeDistOfLaw C (lawB p) y) ∧
        (∃ δA, cssMaxAbsExcessRiskOfLaws C P K (lawA p) (lawB p) δA =
          cssMinimaxAbsExcessRiskOfLaws C P K (lawA p) (lawB p)) ∧
        (∃ δR, cssMaxRelExcessRiskOfLaws C P K (lawA p) (lawB p) δR =
          cssMinimaxRelExcessRiskOfLaws C P K (lawA p) (lawB p))) ∧
      0 < a * b / ((a + b) * B) ∧
      (a * b / (a + b) ≤
        Filter.liminf (fun p =>
          cssMinimaxAbsExcessRiskOfLaws C P K (lawA p) (lawB p) / p ^ (C.halfDist + 1)) (𝓝[>] 0)) ∧
      (a * b / ((a + b) * B) ≤
        Filter.liminf (fun p =>
          cssMinimaxRelExcessRiskOfLaws C P K (lawA p) (lawB p)) (𝓝[>] 0)) := by
  classical
  dsimp only
  have hvB_pos : 0 < vB := lt_trans (cssLimitingThreshold_mem_Ioo C P).1 hvB_lo
  have hdef : 0 < (1 / (2 * ((K : ℝ) + 1)) : ℝ) := by positivity
  have hdefK : (1 / (2 * ((K : ℝ) + 1)) : ℝ) < 1 / ((K : ℝ) + 1) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  let fallbackLaw : WaitingTimeLaw :=
    deadTimeWaitingLaw hK hdef hdefK (le_of_lt hvB_pos) hvB_hi
  let lawA : ℝ → WaitingTimeLaw := fun p =>
    if h : 0 < p ∧ p < 1 / ((K : ℝ) + 1) then
      have hp1 : p < 1 := by
        have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
        have hlt : p * ((K : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp h.2
        nlinarith
      deadTimeWaitingLaw hK h.1 h.2 (le_of_lt h.1) hp1
    else fallbackLaw
  let lawB : ℝ → WaitingTimeLaw := fun p =>
    if h : 0 < p ∧ p < 1 / ((K : ℝ) + 1) then
      deadTimeWaitingLaw hK h.1 h.2 (le_of_lt hvB_pos) hvB_hi
    else fallbackLaw
  have hcor := css_relative_risk_corollary C P hK hvB_lo hvB_hi
  have hlaws : ∀ p : ℝ, 0 < p → p < 1 / ((K : ℝ) + 1) →
      (lawA p).rate = p ∧ (lawB p).rate = p ∧
      (∀ k, 1 ≤ k → k < K → returnProb (lawA p).pmf k = 0 ∧ returnProb (lawB p).pmf k = 0) ∧
      returnProb (lawA p).pmf K = p ∧ returnProb (lawB p).pmf K = vB ∧
      cssJointMassOfLaw C P K (lawA p) = cssJointMass C P K p p ∧
      cssJointMassOfLaw C P K (lawB p) = cssJointMass C P K p vB := by
    intro p hp0 hpK
    have hp1 : p < 1 := by
      have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
      have hlt : p * ((K : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hpK
      nlinarith
    have hA_eq : lawA p = deadTimeWaitingLaw hK hp0 hpK (le_of_lt hp0) hp1 := by
      simp only [lawA, hp0, hpK, and_self, ↓reduceDIte]
    have hB_eq : lawB p = deadTimeWaitingLaw hK hp0 hpK (le_of_lt hvB_pos) hvB_hi := by
      simp only [lawB, hp0, hpK, and_self, ↓reduceDIte]
    have hrA : (lawA p).rate = p := by rw [hA_eq]; exact deadTimeWaitingLaw_rate hK hp0 hpK _ _
    have hrB : (lawB p).rate = p := by rw [hB_eq]; exact deadTimeWaitingLaw_rate hK hp0 hpK _ _
    have hretA := deadTimeWaitingLaw_returnProb hK hp0 hpK (le_of_lt hp0) hp1
    have hretB := deadTimeWaitingLaw_returnProb hK hp0 hpK (le_of_lt hvB_pos) hvB_hi
    rw [← hA_eq] at hretA
    rw [← hB_eq] at hretB
    exact ⟨hrA, hrB, fun k hk1 hkK => ⟨hretA.1 k hk1 hkK, hretB.1 k hk1 hkK⟩, hretA.2, hretB.2,
      cssJointMassOfLaw_deadTime C P hK (lawA p) hrA hretA.1 hretA.2,
      cssJointMassOfLaw_deadTime C P hK (lawB p) hrB hretB.1 hretB.2⟩
  have hev_eq_abs : (fun p => cssMinimaxAbsExcessRiskOfLaws C P K (lawA p) (lawB p) / p ^ (C.halfDist + 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun p => cssMinimaxAbsExcessRisk C P K p vB / p ^ (C.halfDist + 1)) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hp
    rcases hlaws p hp.1 hp.2 with ⟨_, _, _, _, _, hJA, hJB⟩
    unfold cssMinimaxAbsExcessRiskOfLaws cssMaxAbsExcessRiskOfLaws cssMinimaxAbsExcessRisk cssMaxAbsExcessRisk
    rw [hJA, hJB]
  have hev_eq_rel : (fun p => cssMinimaxRelExcessRiskOfLaws C P K (lawA p) (lawB p)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun p => cssMinimaxRelExcessRisk C P K p vB) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hp
    rcases hlaws p hp.1 hp.2 with ⟨_, _, _, _, _, hJA, hJB⟩
    unfold cssMinimaxRelExcessRiskOfLaws cssMaxRelExcessRiskOfLaws cssMinimaxRelExcessRisk cssMaxRelExcessRisk
    rw [hJA, hJB]
  refine ⟨lawA, lawB, ?_, hcor.2.2.2.1, ?_, ?_⟩
  · intro p hp0 hpK
    rcases hlaws p hp0 hpK with ⟨hrA, hrB, h0, hretA, hretB, _, _⟩
    rcases css_exists_minimax_decoders C P K (lawA p) (lawB p) with ⟨⟨δA, _, hδA⟩, ⟨δR, _, hδR⟩⟩
    refine ⟨hrA, hrB, h0, hretA, hretB, ?_, ?_, ⟨δA, hδA⟩, ⟨δR, hδR⟩⟩
    · intro Z; rw [hrA, hrB]
      exact multiWordProb_deadTime_horizon_eq p (fun k hk1 hkK => (h0 k hk1 hkK).1)
        (fun k hk1 hkK => (h0 k hk1 hkK).2) Z
    · intro y
      exact cssSyndromeDistOfLaw_deadTime_horizon_eq C (lawA p) (lawB p) hrA hrB
        (fun k hk1 hkK => (h0 k hk1 hkK).1) (fun k hk1 hkK => (h0 k hk1 hkK).2) y
  · rw [Filter.liminf_congr hev_eq_abs]; exact hcor.2.2.2.2.2.2.1
  · rw [Filter.liminf_congr hev_eq_rel]; exact hcor.2.2.2.2.2.2.2

end CSSRelativeRiskSection

end RenewalQEC
