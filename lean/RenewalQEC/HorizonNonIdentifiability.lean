import RenewalQEC.MathlibExt.RenewalProcess
import RenewalQEC.MathlibExt.BayesDecision
import RenewalQEC.ThreeRoundWitness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Finite-Horizon Non-Identifiability and Relative Minimax Risk (Theorem 1, `thm:general_d`)

Formalizes **Theorem 1** (`thm:general_d`, Main Eq. (2), SI Section A.2 `supp:note7`):
* Constructive existence of dead-time stationary renewal laws (`deadTimeWaitingLaw`) with
  `r₁ = ⋯ = r_{K-1} = 0` and `r_K = v ∈ [0, 1)` for every `K ≥ 2` and `0 < p < 1 / (K + 1)`.
* Complete `n`-qubit `K`-round indistinguishability (`horizon_k_indistinguishable`), independent of `v`.
* Complete structural classification of ALL `4^(K+1)` syndrome records of the 3-qubit repetition
  code over `K + 1` rounds (`horizon_k_subleading_classification`): every record outside the
  three leading families (`6` single-boundary, `3(K - 1)` single-interior, `6` boundary-split)
  has at least one logical class with zero `≤ 2`-active-qubit admissible trajectories (independent
  of `v`), contributing at most `O(p³)` to both the Bayes risk and the excess risk of a common decoder.
* Exact leading Bayes risks and decision margins for `v_A = p` and `v_B = 3/4`:
  `R_A*(p) / p² → 3K + 3`, `R_B*(p) / p² → (12K - 9)/4`, `α_K = 2/(K+1)`, `β_K = 5/(8K - 6)`.
* **Main Theorem 1 (`horizon_k_minimax_relative_risk`)**:
  `lim_{p → 0⁺} inf_δ max_{h ∈ {A, B}} (R_h(δ) - R_h*) / R_h* = 10 / (21 K - 7)`.
* Concrete evaluations at `K = 2, 3, 4, 5, 6`: `2/7, 5/28, 10/77, 5/49, 10/119`.
-/

namespace RenewalQEC

open scoped BigOperators Topology
open Filter

/-! ### 1. Dead-time renewal family & admissible trajectories -/

/-- Canonical return-probability sequence with dead time `K - 1` and lag-`K` return `v`. -/
def deadTimeRet (K : ℕ) (v : ℝ) : ℕ → ℝ :=
  fun k => if k = K then v else 0

lemma deadTimeRet_zero {K : ℕ} (v : ℝ) : ∀ k, 1 ≤ k → k < K → deadTimeRet K v k = 0 := by
  intro k _ hk
  simp [deadTimeRet, ne_of_lt hk]

lemma deadTimeRet_K (K : ℕ) (v : ℝ) : deadTimeRet K v K = v := by
  simp [deadTimeRet]

/-- **Theorem 1 (Part 1 — Existence & Horizon-`K` Indistinguishability)**:
For every `K ≥ 2`, `0 < p < 1 / (K + 1)`, and `v₁, v₂ ∈ [0, 1)`, there exist stationary renewal
`WaitingTimeLaw`s realizing rate `p`, dead time `r₁ = ⋯ = r_{K-1} = 0`, and lag-`K` returns
`v₁, v₂` whose complete `n`-qubit `K`-round joint fault distributions are identical. -/
theorem horizon_k_indistinguishable {n K : ℕ} (hK : 2 ≤ K) {p v₁ v₂ : ℝ}
    (hp : 0 < p) (hpK : p < 1 / ((K : ℝ) + 1))
    (hv1 : v₁ ∈ Set.Ico (0 : ℝ) 1) (hv2 : v₂ ∈ Set.Ico (0 : ℝ) 1) :
    let W₁ := deadTimeWaitingLaw hK hp hpK hv1.1 hv1.2
    let W₂ := deadTimeWaitingLaw hK hp hpK hv2.1 hv2.2
    W₁.rate = p ∧ W₂.rate = p ∧
    returnProb W₁.pmf K = v₁ ∧ returnProb W₂.pmf K = v₂ ∧
    (∀ Z : Fin n → Fin K → Bool,
      multiWordProb W₁.rate (returnProb W₁.pmf) Z =
      multiWordProb W₂.rate (returnProb W₂.pmf) Z) := by
  dsimp only
  have hr1 := deadTimeWaitingLaw_rate hK hp hpK hv1.1 hv1.2
  have hr2 := deadTimeWaitingLaw_rate hK hp hpK hv2.1 hv2.2
  have hret1 := deadTimeWaitingLaw_returnProb hK hp hpK hv1.1 hv1.2
  have hret2 := deadTimeWaitingLaw_returnProb hK hp hpK hv2.1 hv2.2
  refine ⟨hr1, hr2, hret1.2, hret2.2, fun Z => ?_⟩
  rw [hr1, hr2]
  exact multiWordProb_deadTime_horizon_eq p hret1.1 hret2.1 Z

/-- A single-site `(K + 1)`-round binary word is admissible under dead time `K - 1` iff its
fault support is `∅`, a singleton `{t}`, or the double-boundary pair `{0, Fin.last K}`. -/
def isAdmissibleWord {K : ℕ} (z : Fin (K + 1) → Bool) : Prop :=
  wordSupport z = ∅ ∨ (wordSupport z).card = 1 ∨ wordSupport z = {0, Fin.last K}

instance {K : ℕ} (z : Fin (K + 1) → Bool) : Decidable (isAdmissibleWord z) := by
  unfold isAdmissibleWord; infer_instance

/-- A 3-qubit `(K + 1)`-round trajectory is admissible iff every qubit executes an admissible word. -/
def isAdmissibleTraj {K : ℕ} (Z : Fin 3 → Fin (K + 1) → Bool) : Prop :=
  ∀ i : Fin 3, isAdmissibleWord (Z i)

instance {K : ℕ} (Z : Fin 3 → Fin (K + 1) → Bool) : Decidable (isAdmissibleTraj Z) := by
  unfold isAdmissibleTraj; infer_instance

/-- Number of active qubits (qubits experiencing at least one fault across `K + 1` rounds). -/
def activeQubits {K : ℕ} (Z : Fin 3 → Fin (K + 1) → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin 3 => wordSupport (Z i) ≠ ∅)).card

lemma wordProb_deadTime_eq_zero_of_not_adm {K : ℕ} (hK : 2 ≤ K) (p v : ℝ)
    {z : Fin (K + 1) → Bool} (hnot : ¬ isAdmissibleWord z) :
    wordProb p (deadTimeRet K v) z = 0 := by
  rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
  dsimp only
  unfold isAdmissibleWord at hnot
  push Not at hnot
  rcases hnot with ⟨h0, h1, hbd⟩
  have hbd1 : ¬(wordSupport z = {0} ∨ wordSupport z = {Fin.last K}) := by
    rintro (heq | heq) <;> exact h1 (by rw [heq]; simp)
  rw [if_neg h0.ne_empty, if_neg hbd1, if_neg h1, if_neg hbd]

lemma multiWordProb_eq_zero_of_not_adm {K : ℕ} (hK : 2 ≤ K) (p v : ℝ)
    {Z : Fin 3 → Fin (K + 1) → Bool} (hnot : ¬ isAdmissibleTraj Z) :
    multiWordProb p (deadTimeRet K v) Z = 0 := by
  unfold isAdmissibleTraj at hnot
  push Not at hnot
  rcases hnot with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (wordProb_deadTime_eq_zero_of_not_adm hK p v hi)

lemma wordProb_deadTime_nonneg {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (z : Fin (K + 1) → Bool) :
    0 ≤ wordProb p (deadTimeRet K v) z := by
  rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
  dsimp only
  split_ifs <;> nlinarith

lemma wordProb_deadTime_le_one {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (z : Fin (K + 1) → Bool) :
    wordProb p (deadTimeRet K v) z ≤ 1 := by
  rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
  dsimp only
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith
  have hp1 : p ≤ 1 := by nlinarith
  split_ifs <;> nlinarith

lemma wordProb_deadTime_le_p_of_nonempty {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {z : Fin (K + 1) → Bool} (hne : wordSupport z ≠ ∅) :
    wordProb p (deadTimeRet K v) z ≤ p := by
  rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
  dsimp only
  rw [if_neg hne]
  split_ifs <;> nlinarith

/-- Key upper bound: every admissible trajectory with `activeQubits Z` faulted qubits has
probability at most `p ^ (activeQubits Z)`. -/
lemma multiWordProb_le_pow_activeQubits {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (Z : Fin 3 → Fin (K + 1) → Bool) :
    multiWordProb p (deadTimeRet K v) Z ≤ p ^ (activeQubits Z) := by
  unfold multiWordProb activeQubits
  set S := Finset.univ.filter (fun i : Fin 3 => wordSupport (Z i) ≠ ∅)
  have hsplit : ∏ i : Fin 3, wordProb p (deadTimeRet K v) (Z i) =
      (∏ i ∈ S, wordProb p (deadTimeRet K v) (Z i)) *
      (∏ i ∈ Finset.univ \ S, wordProb p (deadTimeRet K v) (Z i)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    rw [hu]
  rw [hsplit]
  have h1 : ∏ i ∈ S, wordProb p (deadTimeRet K v) (Z i) ≤ ∏ _i ∈ S, p := by
    refine Finset.prod_le_prod (fun i _ => wordProb_deadTime_nonneg hK hp0 hpK hv0 hv1 (Z i)) ?_
    intro i hi
    exact wordProb_deadTime_le_p_of_nonempty hK hp0 hv0 hv1 (Finset.mem_filter.mp hi).2
  have h2 : ∏ i ∈ Finset.univ \ S, wordProb p (deadTimeRet K v) (Z i) ≤ 1 := by
    refine Finset.prod_le_one (fun i _ => wordProb_deadTime_nonneg hK hp0 hpK hv0 hv1 (Z i)) ?_
    intro i _
    exact wordProb_deadTime_le_one hK hp0 hpK hv0 hv1 (Z i)
  have h1nn : 0 ≤ ∏ i ∈ S, wordProb p (deadTimeRet K v) (Z i) :=
    Finset.prod_nonneg fun i _ => wordProb_deadTime_nonneg hK hp0 hpK hv0 hv1 (Z i)
  have h2nn : 0 ≤ ∏ i ∈ Finset.univ \ S, wordProb p (deadTimeRet K v) (Z i) :=
    Finset.prod_nonneg fun i _ => wordProb_deadTime_nonneg hK hp0 hpK hv0 hv1 (Z i)
  rw [Finset.prod_const] at h1
  calc (∏ i ∈ S, wordProb p (deadTimeRet K v) (Z i)) *
        (∏ i ∈ Finset.univ \ S, wordProb p (deadTimeRet K v) (Z i))
      ≤ (∏ i ∈ S, wordProb p (deadTimeRet K v) (Z i)) * 1 :=
        mul_le_mul_of_nonneg_left h2 h1nn
    _ = ∏ i ∈ S, wordProb p (deadTimeRet K v) (Z i) := mul_one _
    _ ≤ p ^ S.card := h1

/-! ### 2. The three leading syndrome-record families & universal classification lemma -/

/-- Single-qubit syndrome `H e_i` for `i : Fin 3`. -/
def unitSyn (i : Fin 3) : Fin 2 → Bool :=
  rep3Syndrome (fun q => decide (q = i))

lemma unitSyn_ne_zero (i : Fin 3) : unitSyn i ≠ (fun _ => false) := by
  fin_cases i <;> decide

lemma unitSyn_injective : Function.Injective unitSyn := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Single-round excitation record `(0, …, H e_i, …, 0)` at round `t`. -/
def singleRecord {K : ℕ} (i : Fin 3) (t : Fin (K + 1)) : Fin (K + 1) → Fin 2 → Bool :=
  fun s => if s = t then unitSyn i else fun _ => false

/-- Boundary-split syndrome record `(H e_i, 0^{K-1}, H e_j)` for `i ≠ j`. -/
def splitRecord {K : ℕ} (i j : Fin 3) : Fin (K + 1) → Fin 2 → Bool :=
  fun s => if s = 0 then unitSyn i else if s = Fin.last K then unitSyn j else fun _ => false

/-- The `6` single-boundary records `(H e_i, 0^K)` and `(0^K, H e_i)`. -/
def singleBoundaryRecords (K : ℕ) : Finset (Fin (K + 1) → Fin 2 → Bool) :=
  (Finset.univ.image (fun i : Fin 3 => singleRecord (K := K) i 0)) ∪
  (Finset.univ.image (fun i : Fin 3 => singleRecord (K := K) i (Fin.last K)))

/-- The `3(K - 1)` single-interior records `(0^{t-1}, H e_i, 0^{K+1-t})` (`0 < t < K`). -/
def singleInteriorRecords (K : ℕ) : Finset (Fin (K + 1) → Fin 2 → Bool) :=
  ((Finset.univ : Finset (Fin 3)) ×ˢ
    (Finset.univ.filter (fun t : Fin (K + 1) => t ≠ 0 ∧ t ≠ Fin.last K))).image
    (fun p => singleRecord (K := K) p.1 p.2)

/-- The `6` boundary-split records `(H e_i, 0^{K-1}, H e_j)` (`i ≠ j`). -/
def boundarySplitRecords (K : ℕ) : Finset (Fin (K + 1) → Fin 2 → Bool) :=
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 ≠ p.2)).image
    (fun p => splitRecord (K := K) p.1 p.2)

lemma singleRecord_injective {K : ℕ} :
    Function.Injective (fun p : Fin 3 × Fin (K + 1) => singleRecord (K := K) p.1 p.2) := by
  rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
  have ht : t₁ = t₂ := by
    by_contra hne
    have h0 := congrFun h t₁
    simp only [singleRecord, ↓reduceIte, if_neg hne] at h0
    exact unitSyn_ne_zero i₁ h0
  subst ht
  have hi : unitSyn i₁ = unitSyn i₂ := by
    have h0 := congrFun h t₁
    simpa [singleRecord] using h0
  exact Prod.ext (unitSyn_injective hi) rfl

lemma splitRecord_injective {K : ℕ} (hK : 2 ≤ K) :
    Function.Injective (fun p : Fin 3 × Fin 3 => splitRecord (K := K) p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0ne : (Fin.last K : Fin (K + 1)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  have hi : unitSyn i₁ = unitSyn i₂ := by
    have h0 := congrFun h 0
    simpa [splitRecord] using h0
  have hj : unitSyn j₁ = unitSyn j₂ := by
    have hl := congrFun h (Fin.last K)
    simpa [splitRecord, h0ne] using hl
  exact Prod.ext (unitSyn_injective hi) (unitSyn_injective hj)

lemma card_singleBoundaryRecords {K : ℕ} (hK : 2 ≤ K) :
    (singleBoundaryRecords K).card = 6 := by
  unfold singleBoundaryRecords
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun a b h =>
        (Prod.mk.inj (singleRecord_injective h)).1),
      Finset.card_image_of_injective _ (fun a b h =>
        (Prod.mk.inj (singleRecord_injective h)).1)]
    simp
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨j, _, h⟩
    exact h0ne (Prod.mk.inj (singleRecord_injective h)).2.symm

lemma card_singleInteriorRecords {K : ℕ} (hK : 2 ≤ K) :
    (singleInteriorRecords K).card = 3 * (K - 1) := by
  unfold singleInteriorRecords
  rw [Finset.card_image_of_injective _ singleRecord_injective, Finset.card_product]
  have hfilt : (Finset.univ.filter (fun t : Fin (K + 1) => t ≠ 0 ∧ t ≠ Fin.last K)).card = K - 1 := by
    have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hcomp : Finset.univ.filter (fun t : Fin (K + 1) => t ≠ 0 ∧ t ≠ Fin.last K) =
        Finset.univ \ ({0, Fin.last K} : Finset (Fin (K + 1))) := by
      ext t; simp [and_comm]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hu : (Finset.univ : Finset (Fin (K + 1))).card = K + 1 := by simp
    have hp : ({0, Fin.last K} : Finset (Fin (K + 1))).card = 2 := Finset.card_pair h0ne
    omega
  rw [hfilt]
  simp

lemma card_boundarySplitRecords {K : ℕ} (hK : 2 ≤ K) :
    (boundarySplitRecords K).card = 6 := by
  unfold boundarySplitRecords
  rw [Finset.card_image_of_injective _ (splitRecord_injective hK)]
  decide

/-- XOR of a binary word with a constant bit flips parity according to the parity of `c`. -/
lemma wordParity_xor {T : ℕ} (z c : Fin T → Bool) :
    wordParity (fun t => xor (z t) (c t)) = xor (wordParity z) (wordParity c) := by
  unfold wordParity wordSupport
  -- Induct on `s : Finset (Fin T)` counting XOR parity of `s`.
  suffices h : ∀ s : Finset (Fin T),
      decide ((s.filter (fun t => xor (z t) (c t) = true)).card % 2 = 1) =
        xor (decide ((s.filter (fun t => z t = true)).card % 2 = 1))
            (decide ((s.filter (fun t => c t = true)).card % 2 = 1)) by
    exact h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h1 : (insert a t).filter (fun x => xor (z x) (c x) = true) =
        if xor (z a) (c a) = true then insert a (t.filter (fun x => xor (z x) (c x) = true))
        else t.filter (fun x => xor (z x) (c x) = true) := Finset.filter_insert _ _ _
    have h2 : (insert a t).filter (fun x => z x = true) =
        if z a = true then insert a (t.filter (fun x => z x = true))
        else t.filter (fun x => z x = true) := Finset.filter_insert _ _ _
    have h3 : (insert a t).filter (fun x => c x = true) =
        if c a = true then insert a (t.filter (fun x => c x = true))
        else t.filter (fun x => c x = true) := Finset.filter_insert _ _ _
    have ha1 : a ∉ t.filter (fun x => xor (z x) (c x) = true) := fun h => hat (Finset.mem_filter.mp h).1
    have ha2 : a ∉ t.filter (fun x => z x = true) := fun h => hat (Finset.mem_filter.mp h).1
    have ha3 : a ∉ t.filter (fun x => c x = true) := fun h => hat (Finset.mem_filter.mp h).1
    rw [h1, h2, h3]
    cases hza : z a <;> cases hca : c a <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true, Finset.card_insert_of_notMem ha1,
        Finset.card_insert_of_notMem ha2, Finset.card_insert_of_notMem ha3]
    · exact ih
    · revert ih
      generalize (t.filter (fun x => xor (z x) (c x) = true)).card = n1
      generalize (t.filter (fun x => z x = true)).card = n2
      generalize (t.filter (fun x => c x = true)).card = n3
      intro h; rcases Nat.mod_two_eq_zero_or_one n1 with h1' | h1' <;>
        rcases Nat.mod_two_eq_zero_or_one n2 with h2' | h2' <;>
        rcases Nat.mod_two_eq_zero_or_one n3 with h3' | h3' <;>
        simp [Nat.add_mod, h1', h2', h3'] at h ⊢
    · revert ih
      generalize (t.filter (fun x => xor (z x) (c x) = true)).card = n1
      generalize (t.filter (fun x => z x = true)).card = n2
      generalize (t.filter (fun x => c x = true)).card = n3
      intro h; rcases Nat.mod_two_eq_zero_or_one n1 with h1' | h1' <;>
        rcases Nat.mod_two_eq_zero_or_one n2 with h2' | h2' <;>
        rcases Nat.mod_two_eq_zero_or_one n3 with h3' | h3' <;>
        simp [Nat.add_mod, h1', h2', h3'] at h ⊢
    · revert ih
      generalize (t.filter (fun x => xor (z x) (c x) = true)).card = n1
      generalize (t.filter (fun x => z x = true)).card = n2
      generalize (t.filter (fun x => c x = true)).card = n3
      intro h; rcases Nat.mod_two_eq_zero_or_one n1 with h1' | h1' <;>
        rcases Nat.mod_two_eq_zero_or_one n2 with h2' | h2' <;>
        rcases Nat.mod_two_eq_zero_or_one n3 with h3' | h3' <;>
        simp [Nat.add_mod, h1', h2', h3'] at h ⊢

lemma rep3Syndrome_xor_const (x : Fin 3 → Bool) (b : Bool) :
    rep3Syndrome (fun i => xor (x i) b) = rep3Syndrome x := by
  funext c
  fin_cases c <;> simp only [rep3Syndrome, Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one,
    Fin.reduceEq] <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> cases b <;> rfl

lemma rep3Syndrome_eq_iff_xor_const (x y : Fin 3 → Bool) :
    rep3Syndrome x = rep3Syndrome y ↔ ∃ b : Bool, ∀ q : Fin 3, y q = xor (x q) b := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [rep3Syndrome, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
    refine ⟨xor (x 0) (y 0), fun q => ?_⟩
    fin_cases q <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> simp_all
  · rintro ⟨b, hb⟩
    have hy : y = fun q => xor (x q) b := funext hb
    rw [hy, rep3Syndrome_xor_const]

lemma rep3Syndrome_eq_unitSyn_of_unique_true (x : Fin 3 → Bool) (i : Fin 3)
    (hi : x i = true) (hother : ∀ q, q ≠ i → x q = false) :
    rep3Syndrome x = unitSyn i := by
  have hx : x = fun q => decide (q = i) := by
    funext q
    by_cases hq : q = i
    · subst hq; simp [hi]
    · simp [hq, hother q hq]
  rw [hx]; rfl

lemma rep3Syndrome_eq_unitSyn_of_unique_false (x : Fin 3 → Bool) (i : Fin 3)
    (hi : x i = false) (hother : ∀ q, q ≠ i → x q = true) :
    rep3Syndrome x = unitSyn i := by
  have hx : x = fun q => xor (decide (q = i)) true := by
    funext q
    by_cases hq : q = i
    · subst hq; simp [hi]
    · simp [hq, hother q hq]
  rw [hx, rep3Syndrome_xor_const]; rfl

/-- **Universal Subleading Classification Lemma** (covers all `4^(K+1)` records at once!):
For ANY syndrome record `y` outside the three leading families (`singleBoundaryRecords`,
`singleInteriorRecords`, `boundarySplitRecords`), there exists a logical class `ℓ_bad : Bool`
(depending ONLY on `y`, NOT on `p` or `v`) such that EVERY admissible trajectory for `y`
in class `ℓ_bad` has `activeQubits Z = 3`. -/
theorem horizon_k_subleading_classification {K : ℕ} (hK : 2 ≤ K)
    (y : Fin (K + 1) → Fin 2 → Bool)
    (hnot_bd : y ∉ singleBoundaryRecords K)
    (hnot_int : y ∉ singleInteriorRecords K)
    (hnot_sp : y ∉ boundarySplitRecords K) :
    ∃ ℓ_bad : Bool, ∀ Z : Fin 3 → Fin (K + 1) → Bool,
      isAdmissibleTraj Z → rep3SyndromeRecord Z = y → rep3LogicalClass Z = ℓ_bad →
        activeQubits Z = 3 := by
  -- Proof by contradiction: suppose BOTH `false` and `true` admit a trajectory with `activeQubits ≤ 2`.
  by_contra hno
  push Not at hno
  rcases hno false with ⟨Z, hZadm, hZrec, hZcls, hZlt⟩
  rcases hno true with ⟨Z', hZ'adm, hZ'rec, hZ'cls, hZ'lt⟩
  have hZle2 : activeQubits Z ≤ 2 := by
    have hle3 : activeQubits Z ≤ 3 :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    omega
  have hZ'le2 : activeQubits Z' ≤ 2 := by
    have hle3 : activeQubits Z' ≤ 3 :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    omega
  -- Extract inactive qubits `k` for `Z` and `k'` for `Z'`.
  have hex_k : ∃ k : Fin 3, wordSupport (Z k) = ∅ := by
    by_contra hall
    push Not at hall
    have : activeQubits Z = 3 := by
      unfold activeQubits
      have hfilt : Finset.univ.filter (fun i : Fin 3 => wordSupport (Z i) ≠ ∅) = Finset.univ := by
        ext i; simp [(hall i).ne_empty]
      rw [hfilt]; simp
    omega
  have hex_k' : ∃ k' : Fin 3, wordSupport (Z' k') = ∅ := by
    by_contra hall
    push Not at hall
    have : activeQubits Z' = 3 := by
      unfold activeQubits
      have hfilt : Finset.univ.filter (fun i : Fin 3 => wordSupport (Z' i) ≠ ∅) = Finset.univ := by
        ext i; simp [(hall i).ne_empty]
      rw [hfilt]; simp
    omega
  rcases hex_k with ⟨k, hk0⟩
  rcases hex_k' with ⟨k', hk'0⟩
  have hZk_false : ∀ t, Z k t = false := by
    intro t
    by_contra ht
    have htrue : Z k t = true := by cases h : Z k t <;> simp_all
    have hmem : t ∈ wordSupport (Z k) := by simp [wordSupport, htrue]
    rw [hk0] at hmem; simp at hmem
  have hZ'k'_false : ∀ t, Z' k' t = false := by
    intro t
    by_contra ht
    have htrue : Z' k' t = true := by cases h : Z' k' t <;> simp_all
    have hmem : t ∈ wordSupport (Z' k') := by simp [wordSupport, htrue]
    rw [hk'0] at hmem; simp at hmem
  -- Define coset difference `c t = xor (Z 0 t) (Z' 0 t)`; it shifts ALL qubits identically.
  let c : Fin (K + 1) → Bool := fun t => xor (Z 0 t) (Z' 0 t)
  have hshift : ∀ (q : Fin 3) (t : Fin (K + 1)), Z' q t = xor (Z q t) (c t) := by
    intro q t
    have hsyn : rep3Syndrome (fun i => Z i t) = rep3Syndrome (fun i => Z' i t) :=
      (congrFun hZrec t).trans (congrFun hZ'rec t).symm
    rcases (rep3Syndrome_eq_iff_xor_const _ _).mp hsyn with ⟨b, hb⟩
    have hb0 : b = c t := by
      have h0 := hb 0
      dsimp only [c]
      cases hz0 : Z 0 t <;> cases hz'0 : Z' 0 t <;> cases b <;> simp_all
    rw [← hb0]; exact hb q
  -- Opposite logical classes force `wordParity c = true`.
  have hc_odd : wordParity c = true := by
    have hterm : ∀ q, rep3TerminalError Z' q = xor (rep3TerminalError Z q) (wordParity c) := by
      intro q
      unfold rep3TerminalError
      have hq : Z' q = fun t => xor (Z q t) (c t) := funext (hshift q)
      rw [hq, wordParity_xor]
    have hsyn_term : rep3Syndrome (rep3TerminalError Z') = rep3Syndrome (rep3TerminalError Z) := by
      have hfn : rep3TerminalError Z' = fun q => xor (rep3TerminalError Z q) (wordParity c) :=
        funext hterm
      rw [hfn, rep3Syndrome_xor_const]
    have hcls_rel : rep3LogicalClass Z' = xor (rep3LogicalClass Z) (wordParity c) := by
      unfold rep3LogicalClass
      dsimp only
      rw [hsyn_term]
      have h0 := hterm 0
      rw [h0]
      cases rep3TerminalError Z 0 <;> cases wordParity c <;>
        cases rep3RefCorrection (rep3Syndrome (rep3TerminalError Z)) 0 <;> rfl
    rw [hZcls, hZ'cls, Bool.false_xor] at hcls_rel
    exact hcls_rel.symm
  -- Since `Z k = 0`, `Z' k = c`, so `c` is an admissible word of ODD cardinality → singleton `{t*}`!
  have hZ'k_eq_c : Z' k = c := by
    funext t; rw [hshift k t, hZk_false t, Bool.false_xor]
  have hc_adm : isAdmissibleWord c := by rw [← hZ'k_eq_c]; exact hZ'adm k
  have hc_card1 : (wordSupport c).card = 1 := by
    rcases hc_adm with h0 | h1 | hbd
    · exfalso; simp [wordParity, h0] at hc_odd
    · exact h1
    · exfalso
      have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hcard2 : (wordSupport c).card = 2 := by rw [hbd, Finset.card_pair h0ne]
      simp [wordParity, hcard2] at hc_odd
  rcases Finset.card_eq_one.mp hc_card1 with ⟨tStar, htStar⟩
  have hc_at : ∀ t, c t = decide (t = tStar) := by
    intro t
    have hmem : t ∈ wordSupport c ↔ t = tStar := by rw [htStar, Finset.mem_singleton]
    simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases ht : t = tStar
    · have hct : c t = true := hmem.mpr ht
      rw [hct, decide_eq_true ht]
    · have hnf : c t ≠ true := fun h => ht (hmem.mp h)
      cases hct : c t <;> simp_all
  -- Hence `k ≠ k'`, and `Z k' = c` as well.
  have hkk' : k ≠ k' := by
    intro heq
    subst heq
    have h1 : Z' k tStar = true := by rw [hZ'k_eq_c, hc_at tStar]; simp
    rw [hZ'k'_false tStar] at h1
    exact absurd h1 (by decide)
  have hZk'_eq_c : Z k' = c := by
    funext t
    have h := hshift k' t
    rw [hZ'k'_false t] at h
    cases h1 : Z k' t <;> cases h2 : c t <;> simp [h1, h2] at h ⊢
  -- Let `j` be the unique third qubit in `Fin 3 \ {k, k'}`.
  have hex_j : ∃ j : Fin 3, j ≠ k ∧ j ≠ k' ∧ ∀ q : Fin 3, q = k ∨ q = k' ∨ q = j := by
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hkk'
    · exact ⟨2, by decide, by decide, fun q => by fin_cases q <;> decide⟩
    · exact ⟨1, by decide, by decide, fun q => by fin_cases q <;> decide⟩
    · exact ⟨2, by decide, by decide, fun q => by fin_cases q <;> decide⟩
    · exact absurd rfl hkk'
    · exact ⟨0, by decide, by decide, fun q => by fin_cases q <;> decide⟩
    · exact ⟨1, by decide, by decide, fun q => by fin_cases q <;> decide⟩
    · exact ⟨0, by decide, by decide, fun q => by fin_cases q <;> decide⟩
    · exact absurd rfl hkk'
  rcases hex_j with ⟨j, hjk, hjk', hcover⟩
  -- For every `t ≠ tStar`, `c t = false`, so `Z k t = Z k' t = false` and `Z' j t = Z j t`.
  have hother_t : ∀ t, t ≠ tStar →
      Z k t = false ∧ Z k' t = false ∧ Z' j t = Z j t ∧
      y t = if Z j t = true then unitSyn j else (fun _ => false) := by
    intro t ht
    have hct : c t = false := by rw [hc_at t]; simp [ht]
    have h1 : Z k t = false := hZk_false t
    have h2 : Z k' t = false := by rw [hZk'_eq_c, hct]
    have h3 : Z' j t = Z j t := by rw [hshift j t, hct, Bool.xor_false]
    refine ⟨h1, h2, h3, ?_⟩
    rw [← hZrec]
    change rep3Syndrome (fun q => Z q t) = _
    by_cases hjt : Z j t = true
    · rw [if_pos hjt]
      refine rep3Syndrome_eq_unitSyn_of_unique_true _ j hjt fun q hqj => ?_
      rcases hcover q with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact absurd rfl hqj
    · rw [if_neg hjt]
      have hjf : Z j t = false := by cases h : Z j t <;> simp_all
      refine (rep3Syndrome_eq_zero_iff _).mpr fun q => ?_
      have h0f : Z 0 t = false := by
        rcases hcover 0 with h0 | h0 | h0 <;> rw [h0] <;> assumption
      rcases hcover q with rfl | rfl | rfl <;> simp [h1, h2, hjf, h0f]
  -- At round `tStar`, `Z k tStar = false` and `Z k' tStar = true`.
  have hZk'_tStar : Z k' tStar = true := by rw [hZk'_eq_c, hc_at tStar]; simp
  have hy_tStar : y tStar = if Z j tStar = true then unitSyn k else unitSyn k' := by
    rw [← hZrec]
    change rep3Syndrome (fun q => Z q tStar) = _
    by_cases hjt : Z j tStar = true
    · rw [if_pos hjt]
      refine rep3Syndrome_eq_unitSyn_of_unique_false _ k (hZk_false tStar) fun q hqk => ?_
      rcases hcover q with rfl | rfl | rfl
      · exact absurd rfl hqk
      · exact hZk'_tStar
      · exact hjt
    · rw [if_neg hjt]
      have hjf : Z j tStar = false := by cases h : Z j tStar <;> simp_all
      refine rep3Syndrome_eq_unitSyn_of_unique_true _ k' hZk'_tStar fun q hqk' => ?_
      rcases hcover q with rfl | rfl | rfl
      · exact hZk_false tStar
      · exact absurd rfl hqk'
      · exact hjf
  -- Case split on whether `Z j` has a fault at some round `t₁ ≠ tStar`.
  by_cases hex_t1 : ∃ t₁ : Fin (K + 1), t₁ ≠ tStar ∧ Z j t₁ = true
  · rcases hex_t1 with ⟨t₁, ht1ne, hjt1⟩
    -- Either `Z j tStar = true` (so `wordSupport (Z j) = {0, last K}`) or `Z' j tStar = true`
    -- (so `wordSupport (Z' j) = {0, last K}`). In BOTH cases `{tStar, t₁} = {0, last K}` and `y ∈ boundarySplitRecords K`!
    have hpair_bd : ∀ w : Fin (K + 1) → Bool, isAdmissibleWord w →
        w tStar = true → w t₁ = true →
        wordSupport w = {0, Fin.last K} ∧
        ((tStar = 0 ∧ t₁ = Fin.last K) ∨ (tStar = Fin.last K ∧ t₁ = 0)) := by
      intro w hwadm hwtS hwt1
      have hmS : tStar ∈ wordSupport w := by simp [wordSupport, hwtS]
      have hm1 : t₁ ∈ wordSupport w := by simp [wordSupport, hwt1]
      have hcard2 : 2 ≤ (wordSupport w).card := by
        have hsub : ({tStar, t₁} : Finset (Fin (K + 1))) ⊆ wordSupport w := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hmS
          · rw [Finset.mem_singleton.mp hx2]; exact hm1
        have hp : ({tStar, t₁} : Finset (Fin (K + 1))).card = 2 := Finset.card_pair ht1ne.symm
        exact hp ▸ Finset.card_le_card hsub
      have hwbd : wordSupport w = {0, Fin.last K} := by
        rcases hwadm with h0 | h1 | hbd
        · rw [h0] at hcard2; simp at hcard2
        · omega
        · exact hbd
      rw [hwbd] at hmS hm1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmS hm1
      refine ⟨hwbd, ?_⟩
      rcases hmS with rfl | rfl <;> rcases hm1 with h1 | h1
      · exact absurd h1 ht1ne
      · exact Or.inl ⟨rfl, h1⟩
      · exact Or.inr ⟨rfl, h1⟩
      · exact absurd h1 ht1ne
    have hfinish : ∀ (a : Fin 3), a ≠ j → y tStar = unitSyn a →
        (∀ t, t ≠ tStar → t ≠ t₁ → Z j t = false) →
        ((tStar = 0 ∧ t₁ = Fin.last K) ∨ (tStar = Fin.last K ∧ t₁ = 0)) → False := by
      intro a haj hya hrest hbd
      have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · apply hnot_sp
        unfold boundarySplitRecords
        refine Finset.mem_image.mpr ⟨(a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩, ?_⟩
        funext s
        by_cases hs0 : s = 0
        · subst hs0; simp [splitRecord, hya]
        · by_cases hsl : s = Fin.last K
          · subst hsl
            simp only [splitRecord, if_neg h0ne.symm, ↓reduceIte]
            rw [(hother_t (Fin.last K) h0ne.symm).2.2.2, if_pos hjt1]
          · simp only [splitRecord, if_neg hs0, if_neg hsl]
            rw [(hother_t s hs0).2.2.2, if_neg (by rw [hrest s hs0 hsl]; decide)]
      · apply hnot_sp
        unfold boundarySplitRecords
        refine Finset.mem_image.mpr ⟨(j, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj.symm⟩, ?_⟩
        funext s
        by_cases hs0 : s = 0
        · subst hs0
          simp only [splitRecord, ↓reduceIte]
          rw [(hother_t 0 h0ne).2.2.2, if_pos hjt1]
        · by_cases hsl : s = Fin.last K
          · subst hsl; simp [splitRecord, hs0, hya]
          · simp only [splitRecord, if_neg hs0, if_neg hsl]
            rw [(hother_t s hsl).2.2.2, if_neg (by rw [hrest s hsl hs0]; decide)]
    by_cases hjtS : Z j tStar = true
    · rcases hpair_bd (Z j) (hZadm j) hjtS hjt1 with ⟨hwbd, hcases⟩
      rw [if_pos hjtS] at hy_tStar
      refine hfinish k hjk.symm hy_tStar (fun t htS ht1 => ?_) hcases
      by_contra hnf
      have htr : Z j t = true := by cases h : Z j t <;> simp_all
      have hm : t ∈ wordSupport (Z j) := by simp [wordSupport, htr]
      rw [hwbd] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hcases with ⟨hS, h1⟩ | ⟨hS, h1⟩
      · rw [hS] at htS; rw [h1] at ht1; rcases hm with h | h <;> contradiction
      · rw [hS] at htS; rw [h1] at ht1; rcases hm with h | h <;> contradiction
    · have hjf : Z j tStar = false := by cases h : Z j tStar <;> simp_all
      have hZ'jtS : Z' j tStar = true := by
        rw [hshift j tStar, hjf, hc_at tStar]; simp
      have hZ'jt1 : Z' j t₁ = true := by
        rw [(hother_t t₁ ht1ne).2.2.1, hjt1]
      rcases hpair_bd (Z' j) (hZ'adm j) hZ'jtS hZ'jt1 with ⟨hwbd, hcases⟩
      rw [if_neg hjtS] at hy_tStar
      refine hfinish k' hjk'.symm hy_tStar (fun t htS ht1 => ?_) hcases
      by_contra hnf
      have htr : Z j t = true := by cases h : Z j t <;> simp_all
      have htr' : Z' j t = true := by rw [(hother_t t htS).2.2.1, htr]
      have hm : t ∈ wordSupport (Z' j) := by simp [wordSupport, htr']
      rw [hwbd] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hcases with ⟨hS, h1⟩ | ⟨hS, h1⟩
      · rw [hS] at htS; rw [h1] at ht1; rcases hm with h | h <;> contradiction
      · rw [hS] at htS; rw [h1] at ht1; rcases hm with h | h <;> contradiction
  · -- No `t₁ ≠ tStar` has `Z j t₁ = true` → `y` is a single-boundary or single-interior record!
    push Not at hex_t1
    let a : Fin 3 := if Z j tStar = true then k else k'
    have hy_single : y = singleRecord a tStar := by
      funext t
      by_cases ht : t = tStar
      · subst ht
        simp only [singleRecord, ↓reduceIte, hy_tStar, a]
        split_ifs <;> rfl
      · simp only [singleRecord, if_neg ht]
        rw [(hother_t t ht).2.2.2, if_neg (hex_t1 t ht)]
    by_cases hbd : tStar = 0 ∨ tStar = Fin.last K
    · apply hnot_bd
      unfold singleBoundaryRecords
      rcases hbd with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hy_single.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hy_single.symm⟩)
    · push Not at hbd
      apply hnot_int
      unfold singleInteriorRecords
      exact Finset.mem_image.mpr ⟨(a, tStar),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd⟩⟩,
        hy_single.symm⟩

/-! ### 3. Exact leading weights on the three leading families -/

/-- Upper bound on the sum of probabilities of all `activeQubits = 3` trajectories on a record. -/
lemma sum_active3_le {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (S : Finset (Fin 3 → Fin (K + 1) → Bool))
    (hall : ∀ Z ∈ S, isAdmissibleTraj Z → activeQubits Z = 3) :
    ∑ Z ∈ S, multiWordProb p (deadTimeRet K v) Z ≤ (2 ^ (3 * (K + 1)) : ℝ) * p ^ 3 := by
  have hterm : ∀ Z ∈ S, multiWordProb p (deadTimeRet K v) Z ≤ p ^ 3 := by
    intro Z hZ
    by_cases hadm : isAdmissibleTraj Z
    · have h3 := hall Z hZ hadm
      exact (multiWordProb_le_pow_activeQubits hK hp0 hpK hv0 hv1 Z).trans_eq (by rw [h3])
    · rw [multiWordProb_eq_zero_of_not_adm hK p v hadm]
      exact pow_nonneg hp0 3
  calc ∑ Z ∈ S, multiWordProb p (deadTimeRet K v) Z
      ≤ ∑ _Z ∈ S, p ^ 3 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * p ^ 3 := by simp
    _ ≤ ((Fintype.card (Fin 3 → Fin (K + 1) → Bool)) : ℝ) * p ^ 3 := by
        gcongr; exact Finset.card_le_univ S
    _ = (2 ^ (3 * (K + 1)) : ℝ) * p ^ 3 := by
        have hc : Fintype.card (Fin 3 → Fin (K + 1) → Bool) = 2 ^ (3 * (K + 1)) := by
          simp [Fintype.card_bool, pow_mul, mul_comm]
        rw [hc]; norm_cast

/-- Convenience constant `C_K = 2 ^ (3 * (K + 1))` bounding `O(p^3)` trajectory tails per record. -/
noncomputable def tailBoundConst (K : ℕ) : ℝ := (2 ^ (3 * (K + 1)) : ℝ)

lemma tailBoundConst_nonneg (K : ℕ) : 0 ≤ tailBoundConst K := by
  unfold tailBoundConst; positivity

/-- Helper: decomposing `rep3JointMass` into a specified finite set `L` of `≤ 2`-qubit trajectories
plus an `O(p^3)` remainder bounded by `tailBoundConst K * p^3`. -/
lemma rep3JointMass_decomp {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (y : Fin (K + 1) → Fin 2 → Bool) (ℓ : Bool)
    (L : Finset (Fin 3 → Fin (K + 1) → Bool))
    (hLsub : ∀ Z ∈ L, rep3SyndromeRecord Z = y ∧ rep3LogicalClass Z = ℓ)
    (hrest : ∀ Z, isAdmissibleTraj Z → rep3SyndromeRecord Z = y → rep3LogicalClass Z = ℓ →
      Z ∉ L → activeQubits Z = 3) :
    (∑ Z ∈ L, multiWordProb p (deadTimeRet K v) Z) ≤ rep3JointMass p (deadTimeRet K v) y ℓ ∧
    rep3JointMass p (deadTimeRet K v) y ℓ ≤
      (∑ Z ∈ L, multiWordProb p (deadTimeRet K v) Z) + tailBoundConst K * p ^ 3 := by
  unfold rep3JointMass
  set F := Finset.univ.filter (fun Z : Fin 3 → Fin (K + 1) → Bool =>
    rep3SyndromeRecord Z = y ∧ rep3LogicalClass Z = ℓ)
  have hsub : L ⊆ F := fun Z hZ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLsub Z hZ⟩
  have hsplit : ∑ Z ∈ F, multiWordProb p (deadTimeRet K v) Z =
      (∑ Z ∈ L, multiWordProb p (deadTimeRet K v) Z) +
      (∑ Z ∈ F \ L, multiWordProb p (deadTimeRet K v) Z) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  rw [hsplit]
  have hnn : 0 ≤ ∑ Z ∈ F \ L, multiWordProb p (deadTimeRet K v) Z := by
    refine Finset.sum_nonneg fun Z _ => Finset.prod_nonneg fun i _ =>
      wordProb_deadTime_nonneg hK hp0 hpK hv0 hv1 (Z i)
  have hub : ∑ Z ∈ F \ L, multiWordProb p (deadTimeRet K v) Z ≤ tailBoundConst K * p ^ 3 := by
    refine sum_active3_le hK hp0 hpK hv0 hv1 (F \ L) fun Z hZ hadm => ?_
    rcases Finset.mem_sdiff.mp hZ with ⟨hZF, hZnotL⟩
    rcases (Finset.mem_filter.mp hZF).2 with ⟨hy, hℓ⟩
    exact hrest Z hadm hy hℓ hZnotL
  exact ⟨by linarith, by linarith⟩

/-- Explicit single-excitation trajectory `Z(i, t)` faulting ONLY on qubit `i` at round `t`,
and its complemented partner `Z̄(i, t)` faulting on the OTHER two qubits at round `t`. -/
def singleTraj {K : ℕ} (i : Fin 3) (t : Fin (K + 1)) : Fin 3 → Fin (K + 1) → Bool :=
  fun q s => decide (q = i ∧ s = t)

def compSingleTraj {K : ℕ} (i : Fin 3) (t : Fin (K + 1)) : Fin 3 → Fin (K + 1) → Bool :=
  fun q s => decide (q ≠ i ∧ s = t)

lemma singleTraj_syndrome_and_class {K : ℕ} (i : Fin 3) (t : Fin (K + 1)) :
    rep3SyndromeRecord (singleTraj (K := K) i t) = singleRecord i t ∧
    rep3LogicalClass (singleTraj (K := K) i t) = false ∧
    rep3SyndromeRecord (compSingleTraj (K := K) i t) = singleRecord i t ∧
    rep3LogicalClass (compSingleTraj (K := K) i t) = true := by
  have hsupp_s : ∀ q : Fin 3, wordSupport (singleTraj (K := K) i t q) =
      if q = i then {t} else ∅ := by
    intro q; ext s
    by_cases hq : q = i <;> simp [wordSupport, singleTraj, hq]
  have hsupp_c : ∀ q : Fin 3, wordSupport (compSingleTraj (K := K) i t q) =
      if q ≠ i then {t} else ∅ := by
    intro q; ext s
    by_cases hq : q = i <;> simp [wordSupport, compSingleTraj, hq]
  have hpar_s : rep3TerminalError (singleTraj (K := K) i t) = fun q => decide (q = i) := by
    funext q; unfold rep3TerminalError wordParity; rw [hsupp_s q]
    by_cases hq : q = i <;> simp [hq]
  have hpar_c : rep3TerminalError (compSingleTraj (K := K) i t) = fun q => decide (q ≠ i) := by
    funext q; unfold rep3TerminalError wordParity; rw [hsupp_c q]
    by_cases hq : q = i <;> simp [hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext s
    by_cases hs : s = t
    · subst hs; simp only [rep3SyndromeRecord, singleRecord, ↓reduceIte]
      exact rep3Syndrome_eq_unitSyn_of_unique_true _ i (by simp [singleTraj])
        (fun q hq => by simp [singleTraj, hq])
    · simp only [rep3SyndromeRecord, singleRecord, if_neg hs]
      exact (rep3Syndrome_eq_zero_iff _).mpr fun q => by simp [singleTraj, hs]
  · unfold rep3LogicalClass
    rw [hpar_s]
    fin_cases i <;> decide
  · funext s
    by_cases hs : s = t
    · subst hs; simp only [rep3SyndromeRecord, singleRecord, ↓reduceIte]
      exact rep3Syndrome_eq_unitSyn_of_unique_false _ i (by simp [compSingleTraj])
        (fun q hq => by simp [compSingleTraj, hq])
    · simp only [rep3SyndromeRecord, singleRecord, if_neg hs]
      exact (rep3Syndrome_eq_zero_iff _).mpr fun q => by simp [compSingleTraj, hs]
  · unfold rep3LogicalClass
    rw [hpar_c]
    fin_cases i <;> decide

/-- Uniqueness of `≤ 2`-qubit admissible trajectories on `singleRecord i t`:
any admissible trajectory for `singleRecord i t` with `activeQubits < 3` is either
`singleTraj i t` (class `false`) or `compSingleTraj i t` (class `true`). -/
lemma singleRecord_unique_le2 {K : ℕ} (i : Fin 3) (t : Fin (K + 1))
    (Z : Fin 3 → Fin (K + 1) → Bool)
    (hrec : rep3SyndromeRecord Z = singleRecord i t)
    (hlt : activeQubits Z ≠ 3) :
    Z = singleTraj i t ∨ Z = compSingleTraj i t := by
  -- Some qubit `k` is completely inactive (`Z k = 0`), fixing the coset bit in every round!
  have hex_k : ∃ k : Fin 3, ∀ s, Z k s = false := by
    by_contra hall
    push Not at hall
    apply hlt
    unfold activeQubits
    have hfilt : Finset.univ.filter (fun q : Fin 3 => wordSupport (Z q) ≠ ∅) = Finset.univ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hall q with ⟨s, hs⟩
      have htr : Z q s = true := by cases h : Z q s <;> simp_all
      have hne : wordSupport (Z q) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨s, by simp [wordSupport, htr]⟩
      simp [hne]
    rw [hfilt]; simp
  rcases hex_k with ⟨k, hk⟩
  -- For every `s ≠ t`, `rep3Syndrome (Z · s) = 0` and `Z k s = false` forces `Z q s = false` for all `q`.
  have hzero_other : ∀ q s, s ≠ t → Z q s = false := by
    intro q s hst
    have hs0 : rep3Syndrome (fun r => Z r s) = (fun _ => false) := by
      have := congrFun hrec s; simpa [rep3SyndromeRecord, singleRecord, hst] using this
    have hall_eq := (rep3Syndrome_eq_zero_iff _).mp hs0
    have h0 := hall_eq k
    have hq := hall_eq q
    rw [hk s] at h0
    rw [hq, ← h0]
  -- At round `t`, `rep3Syndrome (Z · t) = unitSyn i` gives `Z q t = xor (decide (q = i)) c`.
  have hsyn_t : rep3Syndrome (fun r => decide (r = i)) = rep3Syndrome (fun r => Z r t) := by
    have := congrFun hrec t; simpa [rep3SyndromeRecord, singleRecord, unitSyn] using this.symm
  rcases (rep3Syndrome_eq_iff_xor_const _ _).mp hsyn_t with ⟨c, hc⟩
  cases c
  · left
    funext q s
    by_cases hst : s = t
    · subst hst; simp [hc q, singleTraj]
    · simp [singleTraj, hst, hzero_other q s hst]
  · right
    funext q s
    by_cases hst : s = t
    · subst hst; simp [hc q, compSingleTraj]
    · simp [compSingleTraj, hst, hzero_other q s hst]

/-- Exact leading weights on any single-boundary or single-interior record `singleRecord i t`. -/
theorem singleRecord_masses {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (i : Fin 3) (t : Fin (K + 1)) :
    let aK := 1 - ((K : ℝ) + 1) * p + p * v
    let w1 := if t = 0 ∨ t = Fin.last K then p * (1 - v) else p
    let W := rep3JointMass (T := K + 1) p (deadTimeRet K v)
    w1 * aK ^ 2 ≤ W (singleRecord i t) false ∧
    W (singleRecord i t) false ≤ w1 * aK ^ 2 + tailBoundConst K * p ^ 3 ∧
    w1 ^ 2 * aK ≤ W (singleRecord i t) true ∧
    W (singleRecord i t) true ≤ w1 ^ 2 * aK + tailBoundConst K * p ^ 3 := by
  dsimp only
  set aK := 1 - ((K : ℝ) + 1) * p + p * v
  set w1 := if t = 0 ∨ t = Fin.last K then p * (1 - v) else p
  have hsc := singleTraj_syndrome_and_class (K := K) i t
  have hprob_empty : wordProb p (deadTimeRet K v) (fun _ : Fin (K + 1) => false) = aK := by
    rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
    have he : wordSupport (fun _ : Fin (K + 1) => false) = ∅ := by ext s; simp [wordSupport]
    simp [he, aK]
  have hprob_one : wordProb p (deadTimeRet K v) (fun s => decide (s = t)) = w1 := by
    rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
    have hs : wordSupport (fun s : Fin (K + 1) => decide (s = t)) = {t} := by
      ext s; simp [wordSupport]
    dsimp only
    rw [hs, if_neg (Finset.singleton_ne_empty t)]
    by_cases hbd : t = 0 ∨ t = Fin.last K
    · have hbd' : ({t} : Finset (Fin (K + 1))) = {0} ∨ ({t} : Finset (Fin (K + 1))) = {Fin.last K} := by
        rcases hbd with rfl | rfl <;> simp
      dsimp only [w1]
      rw [if_pos hbd', if_pos hbd]
    · have hbd' : ¬(({t} : Finset (Fin (K + 1))) = {0} ∨ ({t} : Finset (Fin (K + 1))) = {Fin.last K}) := by
        rintro (h | h)
        · exact hbd (Or.inl (Finset.singleton_injective h))
        · exact hbd (Or.inr (Finset.singleton_injective h))
      dsimp only [w1]
      rw [if_neg hbd', if_pos (Finset.card_singleton t), if_neg hbd]
  have hp_single : multiWordProb p (deadTimeRet K v) (singleTraj i t) = w1 * aK ^ 2 := by
    unfold multiWordProb
    rw [Fin.prod_univ_three]
    have hq : ∀ q : Fin 3, wordProb p (deadTimeRet K v) (singleTraj (K := K) i t q) =
        if q = i then w1 else aK := by
      intro q
      by_cases h : q = i
      · rw [if_pos h]
        have hf : singleTraj (K := K) i t q = fun s => decide (s = t) := by
          funext s; simp [singleTraj, h]
        rw [hf, hprob_one]
      · rw [if_neg h]
        have hf : singleTraj (K := K) i t q = fun _ => false := by
          funext s; simp [singleTraj, h]
        rw [hf, hprob_empty]
    rw [hq 0, hq 1, hq 2]
    fin_cases i
    · rw [if_pos (by decide), if_neg (by decide), if_neg (by decide)]; ring
    · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide)]; ring
    · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; ring
  have hp_comp : multiWordProb p (deadTimeRet K v) (compSingleTraj i t) = w1 ^ 2 * aK := by
    unfold multiWordProb
    rw [Fin.prod_univ_three]
    have hq : ∀ q : Fin 3, wordProb p (deadTimeRet K v) (compSingleTraj (K := K) i t q) =
        if q = i then aK else w1 := by
      intro q
      by_cases h : q = i
      · rw [if_pos h]
        have hf : compSingleTraj (K := K) i t q = fun _ => false := by
          funext s; simp [compSingleTraj, h]
        rw [hf, hprob_empty]
      · rw [if_neg h]
        have hf : compSingleTraj (K := K) i t q = fun s => decide (s = t) := by
          funext s; simp [compSingleTraj, h]
        rw [hf, hprob_one]
    rw [hq 0, hq 1, hq 2]
    fin_cases i
    · rw [if_pos (by decide), if_neg (by decide), if_neg (by decide)]; ring
    · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide)]; ring
    · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; ring
  have hdec0 := rep3JointMass_decomp hK hp0 hpK hv0 hv1 (singleRecord i t) false {singleTraj i t}
    (fun Z hZ => by rw [Finset.mem_singleton.mp hZ]; exact ⟨hsc.1, hsc.2.1⟩)
    (fun Z _ hy hℓ hnot => by
      by_contra hne3
      rcases singleRecord_unique_le2 i t Z hy hne3 with rfl | rfl
      · exact hnot (Finset.mem_singleton_self _)
      · rw [hsc.2.2.2] at hℓ; exact absurd hℓ (by decide))
  have hdec1 := rep3JointMass_decomp hK hp0 hpK hv0 hv1 (singleRecord i t) true {compSingleTraj i t}
    (fun Z hZ => by rw [Finset.mem_singleton.mp hZ]; exact ⟨hsc.2.2.1, hsc.2.2.2⟩)
    (fun Z _ hy hℓ hnot => by
      by_contra hne3
      rcases singleRecord_unique_le2 i t Z hy hne3 with rfl | rfl
      · rw [hsc.2.1] at hℓ; exact absurd hℓ (by decide)
      · exact hnot (Finset.mem_singleton_self _))
  rw [Finset.sum_singleton, hp_single] at hdec0
  rw [Finset.sum_singleton, hp_comp] at hdec1
  exact ⟨hdec0.1, hdec0.2, hdec1.1, hdec1.2⟩

/-- The three `≤ 2`-qubit admissible trajectories on the boundary-split record `splitRecord i j` (`i ≠ j`):
* `splitUnflipTraj i j`: qubit `i` at round `0`, qubit `j` at round `K` (class `true` relative to `e_k`, weight `b_K² a_K`).
* `splitFlipTraj1 i j`: qubit `i` at `{0, K}`, qubit `k` at round `K` (class `false`, weight `c_K b_K a_K`).
* `splitFlipTraj2 i j`: qubit `j` at `{0, K}`, qubit `k` at round `0` (class `false`, weight `c_K b_K a_K`). -/
def thirdQubit (i j : Fin 3) : Fin 3 :=
  if (0 : Fin 3) ≠ i ∧ (0 : Fin 3) ≠ j then 0
  else if (1 : Fin 3) ≠ i ∧ (1 : Fin 3) ≠ j then 1
  else 2

lemma thirdQubit_spec {i j : Fin 3} (hij : i ≠ j) :
    thirdQubit i j ≠ i ∧ thirdQubit i j ≠ j ∧
    ∀ q : Fin 3, q = i ∨ q = j ∨ q = thirdQubit i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    exact ⟨by decide, by decide, fun q => by fin_cases q <;> decide⟩

def splitUnflipTraj {K : ℕ} (i j : Fin 3) : Fin 3 → Fin (K + 1) → Bool :=
  fun q s => decide ((q = i ∧ s = 0) ∨ (q = j ∧ s = Fin.last K))

def splitFlipTraj1 {K : ℕ} (i j : Fin 3) : Fin 3 → Fin (K + 1) → Bool :=
  fun q s => decide ((q = i ∧ (s = 0 ∨ s = Fin.last K)) ∨ (q = thirdQubit i j ∧ s = Fin.last K))

def splitFlipTraj2 {K : ℕ} (i j : Fin 3) : Fin 3 → Fin (K + 1) → Bool :=
  fun q s => decide ((q = j ∧ (s = 0 ∨ s = Fin.last K)) ∨ (q = thirdQubit i j ∧ s = 0))

/-- Exact leading weights on every boundary-split record `splitRecord i j` (`i ≠ j`):
* Unflipped coset (`true`, `e_i ⊕ e_j`): `b_K² a_K + O(p³)`.
* Flipped coset (`false`, `e_k`): `2 c_K b_K a_K + O(p³)`. -/
theorem splitRecord_masses {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {i j : Fin 3} (hij : i ≠ j) :
    let aK := 1 - ((K : ℝ) + 1) * p + p * v
    let bK := p * (1 - v)
    let cK := p * v
    let W := rep3JointMass (T := K + 1) p (deadTimeRet K v)
    2 * cK * bK * aK ≤ W (splitRecord (K := K) i j) false ∧
    W (splitRecord (K := K) i j) false ≤ 2 * cK * bK * aK + tailBoundConst K * p ^ 3 ∧
    bK ^ 2 * aK ≤ W (splitRecord (K := K) i j) true ∧
    W (splitRecord (K := K) i j) true ≤ bK ^ 2 * aK + tailBoundConst K * p ^ 3 := by
  dsimp only
  set aK := 1 - ((K : ℝ) + 1) * p + p * v
  set bK := p * (1 - v)
  set cK := p * v
  set k := thirdQubit i j with hk_def
  have hki : k ≠ i := (thirdQubit_spec hij).1
  have hkj : k ≠ j := (thirdQubit_spec hij).2.1
  have hcov : ∀ q : Fin 3, q = i ∨ q = j ∨ q = k := (thirdQubit_spec hij).2.2
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hprob_empty : wordProb p (deadTimeRet K v) (fun _ : Fin (K + 1) => false) = aK := by
    rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
    have he : wordSupport (fun _ : Fin (K + 1) => false) = ∅ := by ext s; simp [wordSupport]
    simp [he, aK]
  have hprob_0 : wordProb p (deadTimeRet K v) (fun s : Fin (K + 1) => decide (s = 0)) = bK := by
    rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
    have hs : wordSupport (fun s : Fin (K + 1) => decide (s = 0)) = {0} := by
      ext s; simp [wordSupport]
    dsimp only; rw [hs, if_neg (Finset.singleton_ne_empty _), if_pos (Or.inl rfl)]
  have hprob_last : wordProb p (deadTimeRet K v) (fun s => decide (s = Fin.last K)) = bK := by
    rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
    have hs : wordSupport (fun s : Fin (K + 1) => decide (s = Fin.last K)) = {Fin.last K} := by
      ext s; simp [wordSupport]
    dsimp only; rw [hs, if_neg (Finset.singleton_ne_empty _), if_pos (Or.inr rfl)]
  have hprob_both : wordProb p (deadTimeRet K v) (fun s => decide (s = 0 ∨ s = Fin.last K)) = cK := by
    rw [wordProb_deadTime_succ hK p v (deadTimeRet_zero v) (deadTimeRet_K K v)]
    have hs : wordSupport (fun s : Fin (K + 1) => decide (s = 0 ∨ s = Fin.last K)) = {0, Fin.last K} := by
      ext s; simp [wordSupport]
    dsimp only; rw [hs]
    have hc2 : ({0, Fin.last K} : Finset (Fin (K + 1))).card = 2 := Finset.card_pair h0ne
    have hne0 : ({0, Fin.last K} : Finset (Fin (K + 1))) ≠ ∅ := Finset.insert_ne_empty _ _
    have hne1 : ¬(({0, Fin.last K} : Finset (Fin (K + 1))) = {0} ∨
        ({0, Fin.last K} : Finset (Fin (K + 1))) = {Fin.last K}) := by
      rintro (h | h) <;> (have := congrArg Finset.card h; simp [hc2] at this)
    rw [if_neg hne0, if_neg hne1, if_neg (by omega), if_pos rfl]
  -- Evaluate the 3 explicit trajectories' syndrome records, logical classes, and probabilities.
  have hU_rec : rep3SyndromeRecord (splitUnflipTraj (K := K) i j) = splitRecord i j := by
    funext s
    by_cases hs0 : s = 0
    · subst hs0; simp only [rep3SyndromeRecord, splitRecord, ↓reduceIte]
      exact rep3Syndrome_eq_unitSyn_of_unique_true _ i (by simp [splitUnflipTraj])
        (fun q hqi => by simp [splitUnflipTraj, hqi, h0ne])
    · by_cases hsl : s = Fin.last K
      · subst hsl; simp only [rep3SyndromeRecord, splitRecord, if_neg h0ne.symm, ↓reduceIte]
        exact rep3Syndrome_eq_unitSyn_of_unique_true _ j (by simp [splitUnflipTraj])
          (fun q hqj => by simp [splitUnflipTraj, hqj, h0ne.symm])
      · simp only [rep3SyndromeRecord, splitRecord, if_neg hs0, if_neg hsl]
        exact (rep3Syndrome_eq_zero_iff _).mpr fun q => by simp [splitUnflipTraj, hs0, hsl]
  have hF1_rec : rep3SyndromeRecord (splitFlipTraj1 (K := K) i j) = splitRecord i j := by
    funext s
    by_cases hs0 : s = 0
    · subst hs0; simp only [rep3SyndromeRecord, splitRecord, ↓reduceIte]
      exact rep3Syndrome_eq_unitSyn_of_unique_true _ i (by simp [splitFlipTraj1])
        (fun q hqi => by simp [splitFlipTraj1, hqi, h0ne])
    · by_cases hsl : s = Fin.last K
      · subst hsl; simp only [rep3SyndromeRecord, splitRecord, if_neg h0ne.symm, ↓reduceIte]
        refine rep3Syndrome_eq_unitSyn_of_unique_false _ j
          (by simp [splitFlipTraj1, hij.symm, ← hk_def, hkj.symm]) fun q hqj => ?_
        rcases hcov q with hqi | hqj' | hqk
        · rw [hqi]; simp [splitFlipTraj1]
        · exact absurd hqj' hqj
        · rw [hqk]; simp [splitFlipTraj1, ← hk_def]
      · simp only [rep3SyndromeRecord, splitRecord, if_neg hs0, if_neg hsl]
        exact (rep3Syndrome_eq_zero_iff _).mpr fun q => by simp [splitFlipTraj1, hs0, hsl]
  have hF2_rec : rep3SyndromeRecord (splitFlipTraj2 (K := K) i j) = splitRecord i j := by
    funext s
    by_cases hs0 : s = 0
    · subst hs0; simp only [rep3SyndromeRecord, splitRecord, ↓reduceIte]
      refine rep3Syndrome_eq_unitSyn_of_unique_false _ i
        (by simp [splitFlipTraj2, hij, ← hk_def, hki.symm]) fun q hqi => ?_
      rcases hcov q with hqi' | hqj | hqk
      · exact absurd hqi' hqi
      · rw [hqj]; simp [splitFlipTraj2]
      · rw [hqk]; simp [splitFlipTraj2, ← hk_def]
    · by_cases hsl : s = Fin.last K
      · subst hsl; simp only [rep3SyndromeRecord, splitRecord, if_neg h0ne.symm, ↓reduceIte]
        exact rep3Syndrome_eq_unitSyn_of_unique_true _ j (by simp [splitFlipTraj2])
          (fun q hqj => by simp [splitFlipTraj2, hqj, h0ne.symm])
      · simp only [rep3SyndromeRecord, splitRecord, if_neg hs0, if_neg hsl]
        exact (rep3Syndrome_eq_zero_iff _).mpr fun q => by simp [splitFlipTraj2, hs0, hsl]
  have hU_cls : rep3LogicalClass (splitUnflipTraj (K := K) i j) = true := by
    have hte : rep3TerminalError (splitUnflipTraj (K := K) i j) = fun q => decide (q ≠ k) := by
      funext q; unfold rep3TerminalError wordParity
      rcases hcov q with hqi | hqj | hqk
      · rw [hqi]
        have hs : wordSupport (splitUnflipTraj (K := K) i j i) = {0} := by
          ext s; simp [wordSupport, splitUnflipTraj, hij]
        rw [hs]; simp [hki.symm]
      · rw [hqj]
        have hs : wordSupport (splitUnflipTraj (K := K) i j j) = {Fin.last K} := by
          ext s; simp [wordSupport, splitUnflipTraj, hij.symm]
        rw [hs]; simp [hkj.symm]
      · rw [hqk]
        have hs : wordSupport (splitUnflipTraj (K := K) i j k) = ∅ := by
          ext s; simp [wordSupport, splitUnflipTraj, hki, hkj]
        rw [hs]; simp
    unfold rep3LogicalClass; rw [hte]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hF1_cls : rep3LogicalClass (splitFlipTraj1 (K := K) i j) = false := by
    have hte : rep3TerminalError (splitFlipTraj1 (K := K) i j) = fun q => decide (q = k) := by
      funext q; unfold rep3TerminalError wordParity
      rcases hcov q with hqi | hqj | hqk
      · rw [hqi]
        have hs : wordSupport (splitFlipTraj1 (K := K) i j i) = {0, Fin.last K} := by
          ext s; simp [wordSupport, splitFlipTraj1, ← hk_def, hki.symm]
        rw [hs, Finset.card_pair h0ne]; simp [hki.symm]
      · rw [hqj]
        have hs : wordSupport (splitFlipTraj1 (K := K) i j j) = ∅ := by
          ext s; simp [wordSupport, splitFlipTraj1, hij.symm, ← hk_def, hkj.symm]
        rw [hs]; simp [hkj.symm]
      · rw [hqk]
        have hs : wordSupport (splitFlipTraj1 (K := K) i j k) = {Fin.last K} := by
          ext s; simp [wordSupport, splitFlipTraj1, ← hk_def, hki]
        rw [hs]; simp
    unfold rep3LogicalClass; rw [hte]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hF2_cls : rep3LogicalClass (splitFlipTraj2 (K := K) i j) = false := by
    have hte : rep3TerminalError (splitFlipTraj2 (K := K) i j) = fun q => decide (q = k) := by
      funext q; unfold rep3TerminalError wordParity
      rcases hcov q with hqi | hqj | hqk
      · rw [hqi]
        have hs : wordSupport (splitFlipTraj2 (K := K) i j i) = ∅ := by
          ext s; simp [wordSupport, splitFlipTraj2, hij, ← hk_def, hki.symm]
        rw [hs]; simp [hki.symm]
      · rw [hqj]
        have hs : wordSupport (splitFlipTraj2 (K := K) i j j) = {0, Fin.last K} := by
          ext s; simp [wordSupport, splitFlipTraj2, ← hk_def, hkj.symm]
        rw [hs, Finset.card_pair h0ne]; simp [hkj.symm]
      · rw [hqk]
        have hs : wordSupport (splitFlipTraj2 (K := K) i j k) = {0} := by
          ext s; simp [wordSupport, splitFlipTraj2, ← hk_def, hkj]
        rw [hs]; simp
    unfold rep3LogicalClass; rw [hte]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  -- Evaluate the exact probabilities of the 3 trajectories.
  have hprod3 : ∀ (f : Fin 3 → ℝ), (∏ q : Fin 3, f q) = f i * f j * f k := by
    intro f
    rw [Fin.prod_univ_three]
    have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
        (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
        (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
      dsimp only [k]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    rcases hcases with ⟨rfl, rfl, hk'⟩ | ⟨rfl, rfl, hk'⟩ | ⟨rfl, rfl, hk'⟩ |
        ⟨rfl, rfl, hk'⟩ | ⟨rfl, rfl, hk'⟩ | ⟨rfl, rfl, hk'⟩ <;> (rw [hk']; try ring)
  have hU_prob : multiWordProb p (deadTimeRet K v) (splitUnflipTraj (K := K) i j) = bK ^ 2 * aK := by
    unfold multiWordProb; rw [hprod3]
    have hi : splitUnflipTraj (K := K) i j i = fun s => decide (s = 0) := by
      funext s; simp [splitUnflipTraj, hij]
    have hj : splitUnflipTraj (K := K) i j j = fun s => decide (s = Fin.last K) := by
      funext s; simp [splitUnflipTraj, hij.symm]
    have hk : splitUnflipTraj (K := K) i j k = fun _ => false := by
      funext s; simp [splitUnflipTraj, hki, hkj]
    rw [hi, hj, hk, hprob_0, hprob_last, hprob_empty]; ring
  have hF1_prob : multiWordProb p (deadTimeRet K v) (splitFlipTraj1 (K := K) i j) = cK * bK * aK := by
    unfold multiWordProb; rw [hprod3]
    have hi : splitFlipTraj1 (K := K) i j i = fun s => decide (s = 0 ∨ s = Fin.last K) := by
      funext s; simp [splitFlipTraj1, ← hk_def, hki.symm]
    have hj : splitFlipTraj1 (K := K) i j j = fun _ => false := by
      funext s; simp [splitFlipTraj1, hij.symm, ← hk_def, hkj.symm]
    have hk : splitFlipTraj1 (K := K) i j k = fun s => decide (s = Fin.last K) := by
      funext s; simp [splitFlipTraj1, ← hk_def, hki]
    rw [hi, hj, hk, hprob_both, hprob_empty, hprob_last]; ring
  have hF2_prob : multiWordProb p (deadTimeRet K v) (splitFlipTraj2 (K := K) i j) = cK * bK * aK := by
    unfold multiWordProb; rw [hprod3]
    have hi : splitFlipTraj2 (K := K) i j i = fun _ => false := by
      funext s; simp [splitFlipTraj2, hij, ← hk_def, hki.symm]
    have hj : splitFlipTraj2 (K := K) i j j = fun s => decide (s = 0 ∨ s = Fin.last K) := by
      funext s; simp [splitFlipTraj2, ← hk_def, hkj.symm]
    have hk : splitFlipTraj2 (K := K) i j k = fun s => decide (s = 0) := by
      funext s; simp [splitFlipTraj2, ← hk_def, hkj]
    rw [hi, hj, hk, hprob_empty, hprob_both, hprob_0]; ring
  have hFne : splitFlipTraj1 (K := K) i j ≠ splitFlipTraj2 (K := K) i j := by
    intro heq
    have := congrFun (congrFun heq i) 0
    simp [splitFlipTraj1, splitFlipTraj2, hij, ← hk_def, hki.symm] at this
  -- Show any admissible trajectory for `splitRecord i j` with `activeQubits < 3` is one of these 3!
  have huniq : ∀ Z : Fin 3 → Fin (K + 1) → Bool,
      rep3SyndromeRecord Z = splitRecord i j → activeQubits Z ≠ 3 →
      Z = splitUnflipTraj i j ∨ Z = splitFlipTraj1 i j ∨ Z = splitFlipTraj2 i j := by
    intro Z hrec hlt
    have hex_q : ∃ q₀ : Fin 3, ∀ s, Z q₀ s = false := by
      by_contra hall; push Not at hall; apply hlt
      unfold activeQubits
      have hfilt : Finset.univ.filter (fun q : Fin 3 => wordSupport (Z q) ≠ ∅) = Finset.univ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hall q with ⟨s, hs⟩
        have htr : Z q s = true := by cases h : Z q s <;> simp_all
        have hne : wordSupport (Z q) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨s, by simp [wordSupport, htr]⟩
        simp [hne]
      rw [hfilt]; simp
    rcases hex_q with ⟨q₀, hq0⟩
    have hzero_int : ∀ q s, s ≠ 0 → s ≠ Fin.last K → Z q s = false := by
      intro q s hs0 hsl
      have hsyn0 : rep3Syndrome (fun r => Z r s) = (fun _ => false) := by
        have := congrFun hrec s; simpa [rep3SyndromeRecord, splitRecord, hs0, hsl] using this
      have hall := (rep3Syndrome_eq_zero_iff _).mp hsyn0
      have h1 := hall q₀; rw [hq0 s] at h1
      rw [hall q, ← h1]
    have hbd0 : ∃ c0 : Bool, ∀ q, Z q 0 = xor (decide (q = i)) c0 := by
      have hsyn0 : rep3Syndrome (fun r => decide (r = i)) = rep3Syndrome (fun r => Z r 0) := by
        have := congrFun hrec 0; simpa [rep3SyndromeRecord, splitRecord, unitSyn] using this.symm
      exact (rep3Syndrome_eq_iff_xor_const _ _).mp hsyn0
    have hbdL : ∃ cL : Bool, ∀ q, Z q (Fin.last K) = xor (decide (q = j)) cL := by
      have hsynL : rep3Syndrome (fun r => decide (r = j)) = rep3Syndrome (fun r => Z r (Fin.last K)) := by
        have := congrFun hrec (Fin.last K)
        simpa [rep3SyndromeRecord, splitRecord, h0ne.symm, unitSyn] using this.symm
      exact (rep3Syndrome_eq_iff_xor_const _ _).mp hsynL
    rcases hbd0 with ⟨c0, hc0⟩
    rcases hbdL with ⟨cL, hcL⟩
    cases c0 <;> cases cL
    · left
      funext q s
      by_cases hs0 : s = 0
      · subst hs0; simp [hc0 q, splitUnflipTraj, h0ne]
      · by_cases hsl : s = Fin.last K
        · subst hsl; simp [hcL q, splitUnflipTraj, h0ne.symm]
        · simp [hzero_int q s hs0 hsl, splitUnflipTraj, hs0, hsl]
    · right; left
      funext q s
      by_cases hs0 : s = 0
      · subst hs0; simp [hc0 q, splitFlipTraj1, h0ne]
      · by_cases hsl : s = Fin.last K
        · subst hsl; rw [hcL q]
          rcases hcov q with hqi | hqj | hqk
          · rw [hqi]; simp [splitFlipTraj1, hij, ← hk_def]
          · rw [hqj]; simp [splitFlipTraj1, hij.symm, ← hk_def, hkj.symm]
          · rw [hqk]; simp [splitFlipTraj1, hkj, ← hk_def]
        · simp [hzero_int q s hs0 hsl, splitFlipTraj1, hs0, hsl]
    · right; right
      funext q s
      by_cases hs0 : s = 0
      · subst hs0; rw [hc0 q]
        rcases hcov q with hqi | hqj | hqk
        · rw [hqi]; simp [splitFlipTraj2, hij, ← hk_def, hki.symm]
        · rw [hqj]; simp [splitFlipTraj2, hij.symm, ← hk_def]
        · rw [hqk]; simp [splitFlipTraj2, hki, ← hk_def]
      · by_cases hsl : s = Fin.last K
        · subst hsl; simp [hcL q, splitFlipTraj2, h0ne.symm]
        · simp [hzero_int q s hs0 hsl, splitFlipTraj2, hs0, hsl]
    · -- `(c0, cL) = (true, true)` is impossible because `q₀` must vanish at both `0` and `last K`!
      exfalso
      have h1 := hc0 q₀; rw [hq0 0] at h1
      have h2 := hcL q₀; rw [hq0 (Fin.last K)] at h2
      rcases hcov q₀ with hqi | hqj | hqk
      · rw [hqi] at h2; simp [hij] at h2
      · rw [hqj] at h1; simp [hij.symm] at h1
      · rw [hqk] at h1; simp [hki] at h1
  -- Apply `rep3JointMass_decomp` to both logical classes.
  have hdec0 := rep3JointMass_decomp hK hp0 hpK hv0 hv1 (splitRecord i j) false
    {splitFlipTraj1 i j, splitFlipTraj2 i j}
    (fun Z hZ => by
      rcases Finset.mem_insert.mp hZ with rfl | hZ2
      · exact ⟨hF1_rec, hF1_cls⟩
      · rw [Finset.mem_singleton.mp hZ2]; exact ⟨hF2_rec, hF2_cls⟩)
    (fun Z _ hy hℓ hnot => by
      by_contra hne3
      rcases huniq Z hy hne3 with rfl | rfl | rfl
      · rw [hU_cls] at hℓ; exact absurd hℓ (by decide)
      · exact hnot (Finset.mem_insert_self _ _)
      · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hdec1 := rep3JointMass_decomp hK hp0 hpK hv0 hv1 (splitRecord i j) true {splitUnflipTraj i j}
    (fun Z hZ => by rw [Finset.mem_singleton.mp hZ]; exact ⟨hU_rec, hU_cls⟩)
    (fun Z _ hy hℓ hnot => by
      by_contra hne3
      rcases huniq Z hy hne3 with rfl | rfl | rfl
      · exact hnot (Finset.mem_singleton_self _)
      · rw [hF1_cls] at hℓ; exact absurd hℓ (by decide)
      · rw [hF2_cls] at hℓ; exact absurd hℓ (by decide))
  rw [Finset.sum_pair hFne, hF1_prob, hF2_prob] at hdec0
  rw [Finset.sum_singleton, hU_prob] at hdec1
  refine ⟨by linarith, by linarith, hdec1.1, hdec1.2⟩

/-! ### 4. Main Theorem 1 (`thm:general_d`, Eq. (2)): Relative Minimax Risk Limit `10 / (21K - 7)` -/

/-- The horizon-`K` Law A (`v_A = p`) and Law B (`v_B = 3/4`) joint mass tables over `K + 1` rounds. -/
def horizonLawA (K : ℕ) (p : ℝ) : (Fin (K + 1) → Fin 2 → Bool) → Bool → ℝ :=
  rep3JointMass p (deadTimeRet K p)

noncomputable def horizonLawB (K : ℕ) (p : ℝ) : (Fin (K + 1) → Fin 2 → Bool) → Bool → ℝ :=
  rep3JointMass p (deadTimeRet K (3 / 4))

/-- Worst-case relative excess logical risk of a common randomized decoder `δ` across Laws A & B. -/
noncomputable def horizonRelExcessRisk (K : ℕ) (p : ℝ)
    (δ : RandomizedDecoder (Fin (K + 1) → Fin 2 → Bool) Bool) : ℝ :=
  max ((risk (horizonLawA K p) δ - bayesRisk (horizonLawA K p)) / bayesRisk (horizonLawA K p))
      ((risk (horizonLawB K p) δ - bayesRisk (horizonLawB K p)) / bayesRisk (horizonLawB K p))

/-- Minimax relative excess risk `min_δ max_{h ∈ {A, B}} (R_h(δ) - R_h*) / R_h*` over all
common randomized decoders. -/
noncomputable def horizonMinimaxRelRisk (K : ℕ) (p : ℝ) : ℝ :=
  sInf (Set.range (horizonRelExcessRisk K p))

/-- Leading Bayes risk asymptotics for Laws A and B (SI Eqs. (S13)–(S14)):
`R_A*(p) / p² → 3K + 3` and `R_B*(p) / p² → (12K - 9) / 4` as `p → 0⁺`. -/
theorem horizon_bayesRisk_asymptotics {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun p => bayesRisk (horizonLawA K p) / p ^ 2) (𝓝[>] 0) (𝓝 (3 * (K : ℝ) + 3)) ∧
    Tendsto (fun p => bayesRisk (horizonLawB K p) / p ^ 2) (𝓝[>] 0) (𝓝 ((12 * (K : ℝ) - 9) / 4)) := by
  -- Disjoint decomposition of `Finset.univ` into `singleBoundary`, `singleInterior`, `boundarySplit`, and `rest`.
  set S_bd := singleBoundaryRecords K
  set S_int := singleInteriorRecords K
  set S_sp := boundarySplitRecords K
  set S_lead := S_bd ∪ S_int ∪ S_sp
  set S_rest := Finset.univ \ S_lead
  have hdisj_bi : Disjoint S_bd S_int := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    rcases Finset.mem_image.mp h2 with ⟨⟨j, t⟩, hjt, rfl⟩
    have ht := (Finset.mem_filter.mp (Finset.mem_product.mp hjt).2).2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · rcases Finset.mem_image.mp h1a with ⟨i, _, hi⟩
      exact ht.1 (Prod.mk.inj (singleRecord_injective hi)).2.symm
    · rcases Finset.mem_image.mp h1b with ⟨i, _, hi⟩
      exact ht.2 (Prod.mk.inj (singleRecord_injective hi)).2.symm
  have hdisj_sp : Disjoint (S_bd ∪ S_int) S_sp := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    rcases Finset.mem_image.mp h2 with ⟨⟨i, j⟩, hij, rfl⟩
    have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    -- Any singleRecord has at most 1 nonzero round, whereas `splitRecord i j` has 2 (`0` and `last K`).
    have htwo : splitRecord (K := K) i j 0 ≠ (fun _ => false) ∧
        splitRecord (K := K) i j (Fin.last K) ≠ (fun _ => false) := by
      refine ⟨?_, ?_⟩
      · simpa [splitRecord] using unitSyn_ne_zero i
      · simpa [splitRecord, h0ne.symm] using unitSyn_ne_zero j
    have hsingle_elim : ∀ (a : Fin 3) (t : Fin (K + 1)), singleRecord a t ≠ splitRecord i j := by
      intro a t heq
      by_cases ht0 : t = 0
      · have hL := congrFun heq (Fin.last K)
        simp only [singleRecord, ht0, if_neg h0ne.symm] at hL
        exact htwo.2 hL.symm
      · have h0 := congrFun heq 0
        simp only [singleRecord, if_neg (Ne.symm ht0)] at h0
        exact htwo.1 h0.symm
    rcases Finset.mem_union.mp h1 with hbd | hint
    · rcases Finset.mem_union.mp hbd with h1a | h1b
      · rcases Finset.mem_image.mp h1a with ⟨a, _, ha⟩; exact hsingle_elim a 0 ha
      · rcases Finset.mem_image.mp h1b with ⟨a, _, ha⟩; exact hsingle_elim a (Fin.last K) ha
    · rcases Finset.mem_image.mp hint with ⟨⟨a, t⟩, _, ha⟩; exact hsingle_elim a t ha
  -- Helper: compute `Tendsto (fun p => (∑ y ∈ S, min (W p y false) (W p y true)) / p^2)` by splitting into the 4 disjoint parts.
  have hsplit_sum : ∀ (W : (Fin (K + 1) → Fin 2 → Bool) → Bool → ℝ),
      bayesRisk W =
        (∑ y ∈ S_bd, min (W y false) (W y true)) +
        (∑ y ∈ S_int, min (W y false) (W y true)) +
        (∑ y ∈ S_sp, min (W y false) (W y true)) +
        (∑ y ∈ S_rest, min (W y false) (W y true)) := by
    intro W
    rw [bayesRisk_bool]
    have hu : (Finset.univ : Finset (Fin (K + 1) → Fin 2 → Bool)) = S_lead ∪ S_rest :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    rw [hu, Finset.sum_union Finset.disjoint_sdiff]
    dsimp only [S_lead]
    rw [Finset.sum_union hdisj_sp, Finset.sum_union hdisj_bi]
  -- Helper for squeezing a single record's `min / p^2` limit when `min` is sandwiched between `f p` and `g p`.
  have hrest_lim : ∀ (vfn : ℝ → ℝ),
      (∀ᶠ p in 𝓝[>] (0 : ℝ), vfn p ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun p => (∑ y ∈ S_rest,
        min (rep3JointMass p (deadTimeRet K (vfn p)) y false)
            (rep3JointMass p (deadTimeRet K (vfn p)) y true)) / p ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
    intro vfn hv_ev
    have hC_lim : Tendsto (fun p : ℝ => (S_rest.card : ℝ) * tailBoundConst K * p) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ => (S_rest.card : ℝ) * tailBoundConst K * p) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim ?_ ?_
    · filter_upwards [hv_ev, Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hv hp
      have hpK : ((K : ℝ) + 1) * p ≤ 1 := by
        have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        have := (lt_div_iff₀ hKpos).mp hp.2; linarith
      refine div_nonneg (Finset.sum_nonneg fun y _ => le_min ?_ ?_) (sq_nonneg p)
      · exact rep3JointMass_nonneg (wordProb_deadTime_nonneg hK (le_of_lt hp.1) hpK hv.1 hv.2) y false
      · exact rep3JointMass_nonneg (wordProb_deadTime_nonneg hK (le_of_lt hp.1) hpK hv.1 hv.2) y true
    · filter_upwards [hv_ev, Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hv hp
      have hpK : ((K : ℝ) + 1) * p ≤ 1 := by
        have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        have := (lt_div_iff₀ hKpos).mp hp.2; linarith
      have hle : ∑ y ∈ S_rest,
          min (rep3JointMass p (deadTimeRet K (vfn p)) y false)
              (rep3JointMass p (deadTimeRet K (vfn p)) y true) ≤
          (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3) := by
        calc ∑ y ∈ S_rest, min (rep3JointMass p (deadTimeRet K (vfn p)) y false)
                (rep3JointMass p (deadTimeRet K (vfn p)) y true)
            ≤ ∑ _y ∈ S_rest, (tailBoundConst K * p ^ 3) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hnot : y ∉ S_lead := (Finset.mem_sdiff.mp hy).2
              have hnb : y ∉ S_bd := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
              have hni : y ∉ S_int := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
              have hns : y ∉ S_sp := fun h => hnot (Finset.mem_union_right _ h)
              rcases horizon_k_subleading_classification hK y hnb hni hns with ⟨ℓ_bad, hbad⟩
              have hmass : rep3JointMass p (deadTimeRet K (vfn p)) y ℓ_bad ≤
                  tailBoundConst K * p ^ 3 := by
                unfold rep3JointMass tailBoundConst
                exact sum_active3_le hK (le_of_lt hp.1) hpK hv.1 hv.2 _ fun Z hZ hadm =>
                  hbad Z hadm (Finset.mem_filter.mp hZ).2.1 (Finset.mem_filter.mp hZ).2.2
              cases ℓ_bad
              · exact le_trans (min_le_left _ _) hmass
              · exact le_trans (min_le_right _ _) hmass
          _ = (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3) := by simp
      have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp.1
      rw [div_le_iff₀ hp2_pos]
      calc ∑ y ∈ S_rest, min (rep3JointMass p (deadTimeRet K (vfn p)) y false)
              (rep3JointMass p (deadTimeRet K (vfn p)) y true)
          ≤ (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3) := hle
        _ = (S_rest.card : ℝ) * tailBoundConst K * p * p ^ 2 := by ring
  -- Limit of a single-boundary or single-interior record's `min / p^2` when `vfn p → v0 ∈ [0, 1)`.
  have hsingle_lim : ∀ (vfn : ℝ → ℝ) (v0 : ℝ),
      Tendsto vfn (𝓝[>] 0) (𝓝 v0) → v0 ∈ Set.Ico (0 : ℝ) 1 →
      (∀ᶠ p in 𝓝[>] (0 : ℝ), vfn p ∈ Set.Icc (0 : ℝ) 1) →
      (∀ y ∈ S_bd, Tendsto (fun p => min (rep3JointMass p (deadTimeRet K (vfn p)) y false)
          (rep3JointMass p (deadTimeRet K (vfn p)) y true) / p ^ 2) (𝓝[>] 0) (𝓝 ((1 - v0) ^ 2))) ∧
      (∀ y ∈ S_int, Tendsto (fun p => min (rep3JointMass p (deadTimeRet K (vfn p)) y false)
          (rep3JointMass p (deadTimeRet K (vfn p)) y true) / p ^ 2) (𝓝[>] 0) (𝓝 1)) := by
    intro vfn v0 hvlim hv0 hv_ev
    have h1mv0 : 0 < 1 - v0 := sub_pos.mpr hv0.2
    -- Eventually `p` is small enough that `w1 * aK^2 ≥ w1^2 * aK + C p^3`, so `min = W true`!
    have h_small_ev : ∀ᶠ p in 𝓝[>] (0 : ℝ),
        0 < p ∧ ((K : ℝ) + 1) * p ≤ 1 ∧ vfn p ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - v0) / 2 ≤ 1 - vfn p ∧
        (1 / 2 : ℝ) ≤ 1 - ((K : ℝ) + 1) * p + p * vfn p ∧
        tailBoundConst K * p ^ 3 ≤ (1 - vfn p) * p * (1 - ((K : ℝ) + 1) * p + p * vfn p) *
          ((1 - ((K : ℝ) + 1) * p + p * vfn p) - p * (1 - vfn p)) := by
      have hv_close : ∀ᶠ p in 𝓝[>] (0 : ℝ), (1 - v0) / 2 ≤ 1 - vfn p := by
        have hcont : Tendsto (fun p => 1 - vfn p) (𝓝[>] 0) (𝓝 (1 - v0)) :=
          tendsto_const_nhds.sub hvlim
        exact hcont.eventually (le_mem_nhds (by linarith : (1 - v0) / 2 < 1 - v0))
      have ha_close : ∀ᶠ p in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ 1 - ((K : ℝ) + 1) * p + p * vfn p := by
        have hc1 : Continuous (fun p : ℝ => 1 - ((K : ℝ) + 1) * p) := by fun_prop
        have h1 : Tendsto (fun p : ℝ => 1 - ((K : ℝ) + 1) * p) (𝓝[>] 0) (𝓝 1) := by
          simpa using hc1.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun p : ℝ => p * vfn p) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hvlim
        have hcont : Tendsto (fun p => 1 - ((K : ℝ) + 1) * p + p * vfn p) (𝓝[>] 0) (𝓝 1) := by
          simpa using h1.add h2
        exact hcont.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have hgap : ∀ᶠ p in 𝓝[>] (0 : ℝ),
          tailBoundConst K * p ^ 2 ≤ ((1 - v0) / 2) * (1 / 2) * (1 / 4) := by
        have hc : Continuous (fun p : ℝ => tailBoundConst K * p ^ 2) := by fun_prop
        have hcont : Tendsto (fun p : ℝ => tailBoundConst K * p ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        exact hcont.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ((1 - v0) / 2) * (1 / 2) * (1 / 4)))
      filter_upwards [hv_ev, hv_close, ha_close, hgap,
        Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / ((K : ℝ) + 1)) (1 / 4))] with
        p hv hvc hac hgp hp
      have hpK : ((K : ℝ) + 1) * p ≤ 1 := by
        have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        have hp1 : p < 1 / ((K : ℝ) + 1) := lt_of_lt_of_le hp.2 (min_le_left _ _)
        have := (lt_div_iff₀ hKpos).mp hp1; linarith
      have hp4 : p < 1 / 4 := lt_of_lt_of_le hp.2 (min_le_right _ _)
      refine ⟨hp.1, hpK, hv, hvc, hac, ?_⟩
      set aK := 1 - ((K : ℝ) + 1) * p + p * vfn p
      have h14 : (1 / 4 : ℝ) ≤ aK - p * (1 - vfn p) := by nlinarith [hv.1, hv.2]
      have hmul : ((1 - v0) / 2) * (1 / 2) * (1 / 4) ≤ (1 - vfn p) * aK * (aK - p * (1 - vfn p)) := by
        have h1 : ((1 - v0) / 2) * (1 / 2) ≤ (1 - vfn p) * aK :=
          mul_le_mul hvc hac (by norm_num) (by linarith)
        exact mul_le_mul h1 h14 (by norm_num) (mul_nonneg (by linarith) (by linarith))
      calc tailBoundConst K * p ^ 3
          = (tailBoundConst K * p ^ 2) * p := by ring
        _ ≤ (((1 - v0) / 2) * (1 / 2) * (1 / 4)) * p := mul_le_mul_of_nonneg_right hgp (le_of_lt hp.1)
        _ ≤ ((1 - vfn p) * aK * (aK - p * (1 - vfn p))) * p := mul_le_mul_of_nonneg_right hmul (le_of_lt hp.1)
        _ = (1 - vfn p) * p * aK * (aK - p * (1 - vfn p)) := by ring
    constructor
    · intro y hy
      have hex : ∃ i : Fin 3, ∃ t : Fin (K + 1), (t = 0 ∨ t = Fin.last K) ∧ y = singleRecord i t := by
        rcases Finset.mem_union.mp hy with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; exact ⟨i, 0, Or.inl rfl, rfl⟩
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩; exact ⟨i, Fin.last K, Or.inr rfl, rfl⟩
      rcases hex with ⟨i, t, htbd, rfl⟩
      have hlo : Tendsto (fun p => (1 - vfn p) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p))
          (𝓝[>] 0) (𝓝 ((1 - v0) ^ 2)) := by
        have h1 : Tendsto (fun p => (1 - vfn p) ^ 2) (𝓝[>] 0) (𝓝 ((1 - v0) ^ 2)) :=
          (tendsto_const_nhds.sub hvlim).pow 2
        have h2 : Tendsto (fun p => 1 - ((K : ℝ) + 1) * p + p * vfn p) (𝓝[>] 0) (𝓝 1) := by
          simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))).add
            ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hvlim))
        simpa using h1.mul h2
      have hhi : Tendsto (fun p => (1 - vfn p) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p) +
          tailBoundConst K * p) (𝓝[>] 0) (𝓝 ((1 - v0) ^ 2)) := by
        have h3 : Tendsto (fun p : ℝ => tailBoundConst K * p) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun p : ℝ => tailBoundConst K * p) := by fun_prop
          simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        simpa using hlo.add h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [h_small_ev] with p ⟨hp0, hpK, hv, _, _, hcmp⟩
        have hm := singleRecord_masses hK (le_of_lt hp0) hpK hv.1 hv.2 i t
        simp only [if_pos htbd] at hm
        have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
        have hmin_eq : min (rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) false)
            (rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true) =
            rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true := by
          apply min_eq_right
          have hgap : (p * (1 - vfn p)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p) +
              tailBoundConst K * p ^ 3 ≤
              p * (1 - vfn p) * (1 - ((K : ℝ) + 1) * p + p * vfn p) ^ 2 := by linarith
          linarith [hm.1, hm.2.2.2]
        rw [hmin_eq, le_div_iff₀ hp2]
        calc (1 - vfn p) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p) * p ^ 2
            = (p * (1 - vfn p)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p) := by ring
          _ ≤ rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true := hm.2.2.1
      · filter_upwards [h_small_ev] with p ⟨hp0, hpK, hv, _, _, _⟩
        have hm := singleRecord_masses hK (le_of_lt hp0) hpK hv.1 hv.2 i t
        simp only [if_pos htbd] at hm
        have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
        rw [div_le_iff₀ hp2]
        calc min (rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) false)
                (rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true)
            ≤ rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true := min_le_right _ _
          _ ≤ (p * (1 - vfn p)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p) + tailBoundConst K * p ^ 3 :=
              hm.2.2.2
          _ = ((1 - vfn p) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p) + tailBoundConst K * p) * p ^ 2 := by
              ring
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨i, t⟩, hjt, rfl⟩
      have htnot : ¬(t = 0 ∨ t = Fin.last K) := by
        have ht := (Finset.mem_filter.mp (Finset.mem_product.mp hjt).2).2
        tauto
      have hlo : Tendsto (fun p => 1 - ((K : ℝ) + 1) * p + p * vfn p) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))).add
          ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hvlim))
      have hhi : Tendsto (fun p => 1 - ((K : ℝ) + 1) * p + p * vfn p + tailBoundConst K * p)
          (𝓝[>] 0) (𝓝 1) := by
        have h3 : Tendsto (fun p : ℝ => tailBoundConst K * p) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun p : ℝ => tailBoundConst K * p) := by fun_prop
          simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        simpa using hlo.add h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [h_small_ev] with p ⟨hp0, hpK, hv, _, hac, hcmp⟩
        have hm := singleRecord_masses hK (le_of_lt hp0) hpK hv.1 hv.2 i t
        simp only [if_neg htnot] at hm
        have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
        have hmin_eq : min (rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) false)
            (rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true) =
            rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true := by
          apply min_eq_right
          set aK := 1 - ((K : ℝ) + 1) * p + p * vfn p
          have h1 : (1 - vfn p) * p * aK * (aK - p * (1 - vfn p)) ≤ p * aK * (aK - p) := by
            have hstep : p * aK * (aK - p) - (1 - vfn p) * p * aK * (aK - p * (1 - vfn p)) =
                p * aK * (vfn p * aK - p * vfn p * (2 - vfn p)) := by ring
            have hpos : 0 ≤ vfn p * aK - p * vfn p * (2 - vfn p) := by
              have hpa : p * (2 - vfn p) ≤ aK := by
                have hp4 : p ≤ 1 / 4 := by
                  have hK3 : (3 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ K + 1)
                  nlinarith
                nlinarith [hv.1, hv.2]
              nlinarith [hv.1]
            have hpa_nn : 0 ≤ p * aK := mul_nonneg (le_of_lt hp0) (by linarith)
            linarith [mul_nonneg hpa_nn hpos]
          linarith [hm.1, hm.2.2.2]
        rw [hmin_eq, le_div_iff₀ hp2]
        calc (1 - ((K : ℝ) + 1) * p + p * vfn p) * p ^ 2
            = p ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p) := by ring
          _ ≤ rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true := hm.2.2.1
      · filter_upwards [h_small_ev] with p ⟨hp0, hpK, hv, _, _, _⟩
        have hm := singleRecord_masses hK (le_of_lt hp0) hpK hv.1 hv.2 i t
        simp only [if_neg htnot] at hm
        have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
        rw [div_le_iff₀ hp2]
        calc min (rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) false)
                (rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true)
            ≤ rep3JointMass p (deadTimeRet K (vfn p)) (singleRecord i t) true := min_le_right _ _
          _ ≤ p ^ 2 * (1 - ((K : ℝ) + 1) * p + p * vfn p) + tailBoundConst K * p ^ 3 := hm.2.2.2
          _ = (1 - ((K : ℝ) + 1) * p + p * vfn p + tailBoundConst K * p) * p ^ 2 := by ring
  -- Now evaluate Laws A (`v_A = p → 0`) and B (`v_B = 3/4`).
  constructor
  · -- Law A: `v_A(p) = p → 0`.
    have hvA_lim : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hvA_ev : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp using ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    have h1 := hsingle_lim (fun p => p) 0 hvA_lim ⟨le_rfl, zero_lt_one⟩ hvA_ev
    have hspA : ∀ y ∈ S_sp, Tendsto (fun p => min (horizonLawA K p y false)
        (horizonLawA K p y true) / p ^ 2) (𝓝[>] 0) (𝓝 0) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
      have hij' : i ≠ j := (Finset.mem_filter.mp hij).2
      have hhi : Tendsto (fun p : ℝ => 2 * p * (1 - p) * (1 - ((K : ℝ) + 1) * p + p * p) +
          tailBoundConst K * p) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun p : ℝ => 2 * p * (1 - p) * (1 - ((K : ℝ) + 1) * p + p * p) +
            tailBoundConst K * p) := by fun_prop
        simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [hvA_ev, Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hv hp
        have hpK : ((K : ℝ) + 1) * p ≤ 1 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hp.2; linarith
        refine div_nonneg (le_min ?_ ?_) (sq_nonneg p)
        · exact rep3JointMass_nonneg (wordProb_deadTime_nonneg hK (le_of_lt hp.1) hpK hv.1 hv.2) _ false
        · exact rep3JointMass_nonneg (wordProb_deadTime_nonneg hK (le_of_lt hp.1) hpK hv.1 hv.2) _ true
      · filter_upwards [hvA_ev, Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hv hp
        have hpK : ((K : ℝ) + 1) * p ≤ 1 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hp.2; linarith
        have hm := splitRecord_masses hK (le_of_lt hp.1) hpK hv.1 hv.2 hij'
        rw [div_le_iff₀ (sq_pos_of_pos hp.1)]
        calc min (horizonLawA K p (splitRecord i j) false) (horizonLawA K p (splitRecord i j) true)
            ≤ horizonLawA K p (splitRecord i j) false := min_le_left _ _
          _ ≤ 2 * (p * p) * (p * (1 - p)) * (1 - ((K : ℝ) + 1) * p + p * p) + tailBoundConst K * p ^ 3 :=
              hm.2.1
          _ = (2 * p * (1 - p) * (1 - ((K : ℝ) + 1) * p + p * p) + tailBoundConst K * p) * p ^ 2 := by ring
    have hcard_bd : S_bd.card = 6 := card_singleBoundaryRecords hK
    have hcard_int : S_int.card = 3 * (K - 1) := card_singleInteriorRecords hK
    have hsum_bd : Tendsto (fun p => (∑ y ∈ S_bd, min (horizonLawA K p y false)
        (horizonLawA K p y true)) / p ^ 2) (𝓝[>] 0) (𝓝 6) := by
      have h := tendsto_finsetSum S_bd fun y hy => h1.1 y hy
      simp only [Finset.sum_const, hcard_bd, nsmul_eq_mul, sub_zero, one_pow, mul_one,
        Nat.cast_ofNat] at h
      simpa [Finset.sum_div, horizonLawA] using h
    have hsum_int : Tendsto (fun p => (∑ y ∈ S_int, min (horizonLawA K p y false)
        (horizonLawA K p y true)) / p ^ 2) (𝓝[>] 0) (𝓝 (3 * ((K : ℝ) - 1))) := by
      have h := tendsto_finsetSum S_int fun y hy => h1.2 y hy
      simp only [Finset.sum_const, hcard_int, nsmul_eq_mul, mul_one,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at h
      simpa [Finset.sum_div, horizonLawA] using h
    have hsum_sp : Tendsto (fun p => (∑ y ∈ S_sp, min (horizonLawA K p y false)
        (horizonLawA K p y true)) / p ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h := tendsto_finsetSum S_sp fun y hy => hspA y hy
      simp only [Finset.sum_const_zero] at h
      simpa [Finset.sum_div] using h
    have hsum_rest := hrest_lim (fun p => p) hvA_ev
    have htot := ((hsum_bd.add hsum_int).add hsum_sp).add hsum_rest
    have hval : (6 : ℝ) + 3 * ((K : ℝ) - 1) + 0 + 0 = 3 * (K : ℝ) + 3 := by ring
    rw [hval] at htot
    refine htot.congr fun p => ?_
    rw [hsplit_sum (horizonLawA K p)]
    dsimp only [horizonLawA]
    ring
  · -- Law B: `v_B = 3/4`.
    have hvB_ev : ∀ᶠ p in 𝓝[>] (0 : ℝ), (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun _ => by norm_num
    have h1 := hsingle_lim (fun _ => 3 / 4) (3 / 4) tendsto_const_nhds (by norm_num) hvB_ev
    have hspB : ∀ y ∈ S_sp, Tendsto (fun p => min (horizonLawB K p y false)
        (horizonLawB K p y true) / p ^ 2) (𝓝[>] 0) (𝓝 (1 / 16)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
      have hij' : i ≠ j := (Finset.mem_filter.mp hij).2
      have hlo : Tendsto (fun p : ℝ => (1 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)))
          (𝓝[>] 0) (𝓝 (1 / 16)) := by
        have hc : Continuous (fun p : ℝ => (1 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4))) := by
          fun_prop
        simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      have hhi : Tendsto (fun p : ℝ => (1 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) +
          tailBoundConst K * p) (𝓝[>] 0) (𝓝 (1 / 16)) := by
        have hc : Continuous (fun p : ℝ => (1 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) +
            tailBoundConst K * p) := by fun_prop
        simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · have hsm : ∀ᶠ p in 𝓝[>] (0 : ℝ),
            0 < p ∧ ((K : ℝ) + 1) * p ≤ 1 / 2 ∧ tailBoundConst K * p ≤ 5 / 32 := by
          have h1' : ∀ᶠ p in 𝓝[>] (0 : ℝ), tailBoundConst K * p < 5 / 32 := by
            have hc : Tendsto (fun p : ℝ => tailBoundConst K * p) (𝓝[>] 0) (𝓝 0) := by
              have hct : Continuous (fun p : ℝ => tailBoundConst K * p) := by fun_prop
              simpa using hct.tendsto 0 |>.mono_left nhdsWithin_le_nhds
            exact hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 5 / 32))
          filter_upwards [h1', Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * ((K : ℝ) + 1)))] with
            p h1p hp
          refine ⟨hp.1, ?_, le_of_lt h1p⟩
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))).mp hp.2
          linarith
        filter_upwards [hsm] with p ⟨hp0, hpK2, htp⟩
        have hm := splitRecord_masses hK (v := 3 / 4) (le_of_lt hp0) (by linarith) (by norm_num) (by norm_num) hij'
        have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
        -- Show `W true ≤ W false` since `5/16 * aK ≥ 5/32 ≥ C * p`.
        have hmin_eq : min (horizonLawB K p (splitRecord i j) false)
            (horizonLawB K p (splitRecord i j) true) =
            horizonLawB K p (splitRecord i j) true := by
          apply min_eq_right
          set aK := 1 - ((K : ℝ) + 1) * p + p * (3 / 4)
          have haK : 1 / 2 ≤ aK := by dsimp only [aK]; linarith
          have hgap : (p * (1 - 3 / 4)) ^ 2 * aK + tailBoundConst K * p ^ 3 ≤
              2 * (p * (3 / 4)) * (p * (1 - 3 / 4)) * aK := by
            have hdiff : 2 * (p * (3 / 4)) * (p * (1 - 3 / 4)) * aK -
                ((p * (1 - 3 / 4)) ^ 2 * aK + tailBoundConst K * p ^ 3) =
                p ^ 2 * ((5 / 16) * aK - tailBoundConst K * p) := by ring
            have hpos : 0 ≤ (5 / 16) * aK - tailBoundConst K * p := by linarith
            linarith [mul_nonneg (sq_nonneg p) hpos]
          dsimp only [horizonLawB]
          linarith [hm.1, hm.2.2.2]
        rw [hmin_eq, le_div_iff₀ hp2]
        calc (1 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) * p ^ 2
            = (p * (1 - 3 / 4)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) := by ring
          _ ≤ horizonLawB K p (splitRecord i j) true := hm.2.2.1
      · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hp
        have hpK : ((K : ℝ) + 1) * p ≤ 1 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hp.2; linarith
        have hm := splitRecord_masses hK (v := 3 / 4) (le_of_lt hp.1) hpK (by norm_num) (by norm_num) hij'
        rw [div_le_iff₀ (sq_pos_of_pos hp.1)]
        calc min (horizonLawB K p (splitRecord i j) false) (horizonLawB K p (splitRecord i j) true)
            ≤ horizonLawB K p (splitRecord i j) true := min_le_right _ _
          _ ≤ (p * (1 - 3 / 4)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) + tailBoundConst K * p ^ 3 :=
              hm.2.2.2
          _ = ((1 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) + tailBoundConst K * p) * p ^ 2 := by
              ring
    have hcard_bd : S_bd.card = 6 := card_singleBoundaryRecords hK
    have hcard_int : S_int.card = 3 * (K - 1) := card_singleInteriorRecords hK
    have hcard_sp : S_sp.card = 6 := card_boundarySplitRecords hK
    have hsum_bd : Tendsto (fun p => (∑ y ∈ S_bd, min (horizonLawB K p y false)
        (horizonLawB K p y true)) / p ^ 2) (𝓝[>] 0) (𝓝 (6 * (1 / 16))) := by
      have h := tendsto_finsetSum S_bd fun y hy => h1.1 y hy
      simp only [Finset.sum_const, hcard_bd, nsmul_eq_mul, Nat.cast_ofNat] at h
      have hnorm : (6 : ℝ) * (1 - 3 / 4) ^ 2 = 6 * (1 / 16) := by norm_num
      rw [hnorm] at h
      simpa [Finset.sum_div, horizonLawB] using h
    have hsum_int : Tendsto (fun p => (∑ y ∈ S_int, min (horizonLawB K p y false)
        (horizonLawB K p y true)) / p ^ 2) (𝓝[>] 0) (𝓝 (3 * ((K : ℝ) - 1))) := by
      have h := tendsto_finsetSum S_int fun y hy => h1.2 y hy
      simp only [Finset.sum_const, hcard_int, nsmul_eq_mul, mul_one,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at h
      simpa [Finset.sum_div, horizonLawB] using h
    have hsum_sp : Tendsto (fun p => (∑ y ∈ S_sp, min (horizonLawB K p y false)
        (horizonLawB K p y true)) / p ^ 2) (𝓝[>] 0) (𝓝 (6 * (1 / 16))) := by
      have h := tendsto_finsetSum S_sp fun y hy => hspB y hy
      simp only [Finset.sum_const, hcard_sp, nsmul_eq_mul, Nat.cast_ofNat] at h
      simpa [Finset.sum_div] using h
    have hsum_rest := hrest_lim (fun _ => 3 / 4) hvB_ev
    have htot := ((hsum_bd.add hsum_int).add hsum_sp).add hsum_rest
    have hval : (6 : ℝ) * (1 / 16) + 3 * ((K : ℝ) - 1) + 6 * (1 / 16) + 0 = (12 * (K : ℝ) - 9) / 4 := by
      ring
    rw [hval] at htot
    refine htot.congr fun p => ?_
    rw [hsplit_sum (horizonLawB K p)]
    dsimp only [horizonLawB]
    ring

/-- Helper: disjointness of `(singleBoundaryRecords K ∪ singleInteriorRecords K)` from
`boundarySplitRecords K`. -/
private lemma disjoint_single_split {K : ℕ} (hK : 2 ≤ K) :
    Disjoint (singleBoundaryRecords K ∪ singleInteriorRecords K) (boundarySplitRecords K) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  rcases Finset.mem_image.mp h2 with ⟨⟨i, j⟩, _, rfl⟩
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have htwo : splitRecord (K := K) i j 0 ≠ (fun _ => false) ∧
      splitRecord (K := K) i j (Fin.last K) ≠ (fun _ => false) :=
    ⟨by simpa [splitRecord] using unitSyn_ne_zero i,
     by simpa [splitRecord, h0ne.symm] using unitSyn_ne_zero j⟩
  have helim : ∀ (a : Fin 3) (t : Fin (K + 1)), singleRecord a t ≠ splitRecord i j := by
    intro a t heq
    by_cases ht0 : t = 0
    · have hL := congrFun heq (Fin.last K)
      simp only [singleRecord, ht0, if_neg h0ne.symm] at hL; exact htwo.2 hL.symm
    · have h0 := congrFun heq 0
      simp only [singleRecord, if_neg (Ne.symm ht0)] at h0; exact htwo.1 h0.symm
  rcases Finset.mem_union.mp h1 with hbd | hint
  · rcases Finset.mem_union.mp hbd with h1a | h1b
    · rcases Finset.mem_image.mp h1a with ⟨a, _, ha⟩; exact helim a 0 ha
    · rcases Finset.mem_image.mp h1b with ⟨a, _, ha⟩; exact helim a (Fin.last K) ha
  · rcases Finset.mem_image.mp hint with ⟨⟨a, t⟩, _, ha⟩; exact helim a t ha

/-- Explicit `p`-independent randomized decoder attaining the Theorem 1 minimax limit `10 / (21K - 7)`:
* mixes `false` with weight `tStar` and `true` with weight `1 - tStar` on the 6 boundary-split records;
* deterministically predicts `false` on single-boundary and single-interior records;
* deterministically avoids the subleading `activeQubits = 3` class on every remaining record. -/
private noncomputable def horizonTradeoffDecoder {K : ℕ} (hK : 2 ≤ K) (tStar : ℝ)
    (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1) :
    RandomizedDecoder (Fin (K + 1) → Fin 2 → Bool) Bool := by
  classical
  let S_bd := singleBoundaryRecords K
  let S_int := singleInteriorRecords K
  let S_sp := boundarySplitRecords K
  let restBad : (Fin (K + 1) → Fin 2 → Bool) → Bool := fun y =>
    if h : y ∉ S_bd ∧ y ∉ S_int ∧ y ∉ S_sp then
      (horizon_k_subleading_classification hK y h.1 h.2.1 h.2.2).choose
    else false
  exact
    { prob := fun y ℓ =>
        if y ∈ S_sp then (if ℓ = false then tStar else 1 - tStar)
        else if y ∈ S_bd ∪ S_int then (if ℓ = false then 1 else 0)
        else (if ℓ = !(restBad y) then 1 else 0)
      nonneg := fun y ℓ => by
        split_ifs <;> linarith
      sum_one := fun y => by
        have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
        rw [hu, Finset.sum_pair (by decide)]
        by_cases h1 : y ∈ S_sp
        · simp [h1]
        · by_cases h2 : y ∈ S_bd ∪ S_int
          · simp [h1, h2]
          · cases restBad y <;> simp [h1, h2] }

/-- Excess-risk decomposition for `horizonTradeoffDecoder`: zero excess risk on `S_bd ∪ S_int`,
at most `tailBoundConst K * p^3` per record on `S_rest`. -/
private lemma horizonTradeoffDecoder_excess_le {K : ℕ} (hK : 2 ≤ K) {tStar : ℝ}
    (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1) {p v : ℝ}
    (hp0 : 0 < p) (hpK2 : ((K : ℝ) + 1) * p ≤ 1 / 2) (hp4 : p < 1 / 4)
    (hv0 : 0 ≤ v) (hv34 : v ≤ 3 / 4)
    (htl : tailBoundConst K * p ^ 2 ≤ (1 / 4) * (1 / 2) * (1 / 4)) :
    let S_sp := boundarySplitRecords K
    let S_rest := Finset.univ \ (singleBoundaryRecords K ∪ singleInteriorRecords K ∪ S_sp)
    let W := rep3JointMass p (deadTimeRet K v)
    let δStar := horizonTradeoffDecoder hK tStar ht0 ht1
    risk W δStar - bayesRisk W ≤
      (∑ y ∈ S_sp, recordExcessRisk W δStar y) +
      (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3) := by
  classical
  dsimp only
  set S_bd := singleBoundaryRecords K
  set S_int := singleInteriorRecords K
  set S_sp := boundarySplitRecords K
  set S_lead := S_bd ∪ S_int ∪ S_sp
  set S_rest := Finset.univ \ S_lead
  set W := rep3JointMass p (deadTimeRet K v)
  set δStar := horizonTradeoffDecoder hK tStar ht0 ht1
  have hu : (Finset.univ : Finset (Fin (K + 1) → Fin 2 → Bool)) = S_lead ∪ S_rest :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  have hdisj_sp : Disjoint (S_bd ∪ S_int) S_sp := disjoint_single_split hK
  rw [excessRisk_eq_sum, hu, Finset.sum_union Finset.disjoint_sdiff]
  dsimp only [S_lead]
  rw [Finset.sum_union hdisj_sp]
  have hzero_bi : ∑ y ∈ S_bd ∪ S_int, recordExcessRisk W δStar y = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    have hnot_sp : y ∉ S_sp := Finset.disjoint_left.mp hdisj_sp hy
    have hrec_eq : recordExcessRisk W δStar y = maxClassMass W y - W y false := by
      unfold recordExcessRisk
      have hu2 : (Finset.univ : Finset Bool) = {false, true} := by decide
      rw [hu2, Finset.sum_pair (by decide)]
      have hy' : y ∈ singleBoundaryRecords K ∨ y ∈ singleInteriorRecords K := Finset.mem_union.mp hy
      have hpf : δStar.prob y false = 1 := by
        simp [δStar, horizonTradeoffDecoder, S_sp, hnot_sp, hy']
      have hpt : δStar.prob y true = 0 := by
        simp [δStar, horizonTradeoffDecoder, S_sp, hnot_sp, hy']
      rw [hpf, hpt]; ring
    rw [hrec_eq]
    have hex : ∃ i : Fin 3, ∃ t : Fin (K + 1), y = singleRecord i t := by
      rcases Finset.mem_union.mp hy with hbd | hint
      · rcases Finset.mem_union.mp hbd with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; exact ⟨i, 0, rfl⟩
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩; exact ⟨i, Fin.last K, rfl⟩
      · rcases Finset.mem_image.mp hint with ⟨⟨i, t⟩, _, rfl⟩; exact ⟨i, t, rfl⟩
    rcases hex with ⟨i, t, rfl⟩
    have hm := singleRecord_masses hK (le_of_lt hp0) (by linarith) hv0 (by linarith) i t
    set aK := 1 - ((K : ℝ) + 1) * p + p * v
    set w1 := if t = 0 ∨ t = Fin.last K then p * (1 - v) else p
    have haK : 1 / 2 ≤ aK := by dsimp only [aK]; nlinarith
    have hw1_ge : p * (1 / 4) ≤ w1 := by dsimp only [w1]; split_ifs <;> nlinarith
    have hw1_le : w1 ≤ p := by dsimp only [w1]; split_ifs <;> nlinarith
    have hdiff_ge : (1 / 4 : ℝ) ≤ aK - w1 := by linarith
    have hgap : w1 ^ 2 * aK + tailBoundConst K * p ^ 3 ≤ w1 * aK ^ 2 := by
      have hwa : (p * (1 / 4)) * (1 / 2) ≤ w1 * aK :=
        mul_le_mul hw1_ge haK (by norm_num) (by linarith)
      have h1 : (p * (1 / 4)) * (1 / 2) * (1 / 4) ≤ w1 * aK * (aK - w1) :=
        mul_le_mul hwa hdiff_ge (by norm_num) (mul_nonneg (by linarith) (by linarith))
      have h2 : tailBoundConst K * p ^ 3 ≤ ((1 / 4) * (1 / 2) * (1 / 4)) * p := by
        calc tailBoundConst K * p ^ 3 = (tailBoundConst K * p ^ 2) * p := by ring
          _ ≤ ((1 / 4) * (1 / 2) * (1 / 4)) * p := mul_le_mul_of_nonneg_right htl (le_of_lt hp0)
      linarith
    have htrue_le : W (singleRecord i t) true ≤ W (singleRecord i t) false := by
      dsimp only [W]; linarith [hm.1, hm.2.2.2]
    rw [maxClassMass_bool, max_eq_left htrue_le, sub_self]
  have hrest_le : ∑ y ∈ S_rest, recordExcessRisk W δStar y ≤
      (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3) := by
    calc ∑ y ∈ S_rest, recordExcessRisk W δStar y
        ≤ ∑ _y ∈ S_rest, (tailBoundConst K * p ^ 3) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hnot : y ∉ S_lead := (Finset.mem_sdiff.mp hy).2
          have hnb : y ∉ S_bd := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hni : y ∉ S_int := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hns : y ∉ S_sp := fun h => hnot (Finset.mem_union_right _ h)
          have hnbi : y ∉ S_bd ∪ S_int := fun h => hnot (Finset.mem_union_left _ h)
          set ℓbad := (horizon_k_subleading_classification hK y hnb hni hns).choose
          have hbad_spec : ∀ Z, isAdmissibleTraj Z → rep3SyndromeRecord Z = y →
              rep3LogicalClass Z = ℓbad → activeQubits Z = 3 :=
            (horizon_k_subleading_classification hK y hnb hni hns).choose_spec
          have hrec_eq : recordExcessRisk W δStar y = maxClassMass W y - W y (!ℓbad) := by
            unfold recordExcessRisk
            have hu2 : (Finset.univ : Finset Bool) = {false, true} := by decide
            rw [hu2, Finset.sum_pair (by decide)]
            have hprob_f : δStar.prob y false = if false = !ℓbad then 1 else 0 := by
              simp [δStar, horizonTradeoffDecoder, S_bd, S_int, S_sp, hns, hnb, hni, ℓbad]
            have hprob_t : δStar.prob y true = if true = !ℓbad then 1 else 0 := by
              simp [δStar, horizonTradeoffDecoder, S_bd, S_int, S_sp, hns, hnb, hni, ℓbad]
            rw [hprob_f, hprob_t]
            cases ℓbad <;> simp
          rw [hrec_eq]
          have hmass : W y ℓbad ≤ tailBoundConst K * p ^ 3 := by
            unfold W rep3JointMass tailBoundConst
            exact sum_active3_le hK (le_of_lt hp0) (by linarith) hv0 (by linarith) _
              fun Z hZ hadm => hbad_spec Z hadm (Finset.mem_filter.mp hZ).2.1
                (Finset.mem_filter.mp hZ).2.2
          have hnn : 0 ≤ W y (!ℓbad) :=
            rep3JointMass_nonneg (wordProb_deadTime_nonneg hK (le_of_lt hp0) (by linarith)
              hv0 (by linarith)) y _
          have hCnn : 0 ≤ tailBoundConst K * p ^ 3 := by
            unfold tailBoundConst; positivity
          rw [maxClassMass_bool]
          cases hℓ : ℓbad
          · rw [hℓ] at hmass hnn
            simp only [Bool.not_false] at hnn ⊢
            rcases le_total (W y false) (W y true) with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; linarith
          · rw [hℓ] at hmass hnn
            simp only [Bool.not_true] at hnn ⊢
            rcases le_total (W y false) (W y true) with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; linarith
      _ = (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3) := by simp
  linarith

/-- **Main Theorem 1 (`thm:general_d`, Eq. (2) — Finite-horizon non-identifiability and relative risk)**:
For every calibration horizon `K ≥ 2`, among all common randomized decoders restricted to the
shared `K`-round population distribution and the observed `(K + 1)`-round syndrome record,
`lim_{p → 0⁺} inf_δ max_{h ∈ {A, B}} (R_h(δ) - R_h*) / R_h* = 10 / (21 K - 7)`. -/
theorem horizon_k_minimax_relative_risk {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun p => horizonMinimaxRelRisk K p) (𝓝[>] 0) (𝓝 (10 / (21 * (K : ℝ) - 7))) := by
  set S_bd := singleBoundaryRecords K
  set S_int := singleInteriorRecords K
  set S_sp := boundarySplitRecords K
  set S_lead := S_bd ∪ S_int ∪ S_sp
  set S_rest := Finset.univ \ S_lead
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hRA_lim := (horizon_bayesRisk_asymptotics hK).1
  have hRB_lim := (horizon_bayesRisk_asymptotics hK).2
  let αK : ℝ := 2 / ((K : ℝ) + 1)
  let βK : ℝ := 5 / (8 * (K : ℝ) - 6)
  have hαK_pos : 0 < αK := by dsimp only [αK]; positivity
  have hβK_pos : 0 < βK := by dsimp only [βK]; exact div_pos (by norm_num) (by linarith)
  have htradeoff_val : αK * βK / (αK + βK) = 10 / (21 * (K : ℝ) - 7) := by
    have h1 : (K : ℝ) + 1 ≠ 0 := by linarith
    have h2 : 8 * (K : ℝ) - 6 ≠ 0 := by linarith
    have h3 : 21 * (K : ℝ) - 7 ≠ 0 := by linarith
    have h4 : αK + βK ≠ 0 := ne_of_gt (add_pos hαK_pos hβK_pos)
    rw [div_eq_div_iff h4 h3]
    apply mul_left_cancel₀ (mul_ne_zero h1 h2)
    have hα : ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * αK = 2 * (8 * (K : ℝ) - 6) := by
      dsimp only [αK]
      calc ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * (2 / ((K : ℝ) + 1))
          = (8 * (K : ℝ) - 6) * 2 * (((K : ℝ) + 1) / ((K : ℝ) + 1)) := by ring
        _ = 2 * (8 * (K : ℝ) - 6) := by rw [div_self h1]; ring
    have hβ : ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * βK = 5 * ((K : ℝ) + 1) := by
      dsimp only [βK]
      calc ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * (5 / (8 * (K : ℝ) - 6))
          = ((K : ℝ) + 1) * 5 * ((8 * (K : ℝ) - 6) / (8 * (K : ℝ) - 6)) := by ring
        _ = 5 * ((K : ℝ) + 1) := by rw [div_self h2]; ring
    have hαβ : ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * (αK * βK) = 10 := by
      dsimp only [αK, βK]
      calc ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * (2 / ((K : ℝ) + 1) * (5 / (8 * (K : ℝ) - 6)))
          = 10 * (((K : ℝ) + 1) / ((K : ℝ) + 1)) * ((8 * (K : ℝ) - 6) / (8 * (K : ℝ) - 6)) := by ring
        _ = 10 := by rw [div_self h1, div_self h2]; ring
    calc ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * (αK * βK * (21 * (K : ℝ) - 7))
        = (((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * (αK * βK)) * (21 * (K : ℝ) - 7) := by ring
      _ = 10 * (21 * (K : ℝ) - 7) := by rw [hαβ]
      _ = 10 * (2 * (8 * (K : ℝ) - 6) + 5 * ((K : ℝ) + 1)) := by ring
      _ = 10 * (((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * αK +
          ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * βK) := by rw [hα, hβ]
      _ = ((K : ℝ) + 1) * (8 * (K : ℝ) - 6) * (10 * (αK + βK)) := by ring
  let gALo : ℝ → ℝ := fun p =>
    (p * (1 - p)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * p) -
    (2 * (p * p) * (p * (1 - p)) * (1 - ((K : ℝ) + 1) * p + p * p) + tailBoundConst K * p ^ 3)
  let gAHi : ℝ → ℝ := fun p =>
    (p * (1 - p)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * p) + tailBoundConst K * p ^ 3 -
    2 * (p * p) * (p * (1 - p)) * (1 - ((K : ℝ) + 1) * p + p * p)
  let gBLo : ℝ → ℝ := fun p =>
    2 * (p * (3 / 4)) * (p * (1 - 3 / 4)) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) -
    ((p * (1 - 3 / 4)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) + tailBoundConst K * p ^ 3)
  let gBHi : ℝ → ℝ := fun p =>
    2 * (p * (3 / 4)) * (p * (1 - 3 / 4)) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) +
    tailBoundConst K * p ^ 3 -
    (p * (1 - 3 / 4)) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * (3 / 4))
  have hgALo_lim : Tendsto (fun p => gALo p / p ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun p : ℝ =>
        (1 - p) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * p) -
        2 * p * (1 - p) * (1 - ((K : ℝ) + 1) * p + p * p) - tailBoundConst K * p) := by fun_prop
    have h0 : Tendsto (fun p : ℝ =>
        (1 - p) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * p) -
        2 * p * (1 - p) * (1 - ((K : ℝ) + 1) * p + p * p) - tailBoundConst K * p)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    dsimp only [gALo]
    rw [eq_div_iff hp2]; ring
  have hgAHi_lim : Tendsto (fun p => gAHi p / p ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun p : ℝ =>
        (1 - p) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * p) + tailBoundConst K * p -
        2 * p * (1 - p) * (1 - ((K : ℝ) + 1) * p + p * p)) := by fun_prop
    have h0 : Tendsto (fun p : ℝ =>
        (1 - p) ^ 2 * (1 - ((K : ℝ) + 1) * p + p * p) + tailBoundConst K * p -
        2 * p * (1 - p) * (1 - ((K : ℝ) + 1) * p + p * p)) (𝓝[>] 0) (𝓝 1) := by
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    dsimp only [gAHi]
    rw [eq_div_iff hp2]; ring
  have hgBLo_lim : Tendsto (fun p => gBLo p / p ^ 2) (𝓝[>] 0) (𝓝 (5 / 16)) := by
    have hc : Continuous (fun p : ℝ =>
        (5 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) - tailBoundConst K * p) := by fun_prop
    have h0 : Tendsto (fun p : ℝ =>
        (5 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) - tailBoundConst K * p)
        (𝓝[>] 0) (𝓝 (5 / 16)) := by
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    dsimp only [gBLo]
    rw [eq_div_iff hp2]; ring
  have hgBHi_lim : Tendsto (fun p => gBHi p / p ^ 2) (𝓝[>] 0) (𝓝 (5 / 16)) := by
    have hc : Continuous (fun p : ℝ =>
        (5 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) + tailBoundConst K * p) := by fun_prop
    have h0 : Tendsto (fun p : ℝ =>
        (5 / 16 : ℝ) * (1 - ((K : ℝ) + 1) * p + p * (3 / 4)) + tailBoundConst K * p)
        (𝓝[>] 0) (𝓝 (5 / 16)) := by
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    dsimp only [gBHi]
    rw [eq_div_iff hp2]; ring
  let αLo : ℝ → ℝ := fun p => 6 * gALo p / bayesRisk (horizonLawA K p)
  let βLo : ℝ → ℝ := fun p => 6 * gBLo p / bayesRisk (horizonLawB K p)
  let loSeq : ℝ → ℝ := fun p => αLo p * βLo p / (αLo p + βLo p)
  have hvalA : (6 * (1 : ℝ)) / (3 * (K : ℝ) + 3) = αK := by
    dsimp only [αK]
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hvalB : (6 * (5 / 16 : ℝ)) / ((12 * (K : ℝ) - 9) / 4) = βK := by
    dsimp only [βK]
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hαLo_lim : Tendsto αLo (𝓝[>] 0) (𝓝 αK) := by
    have hq : Tendsto (fun p => (6 * (gALo p / p ^ 2)) / (bayesRisk (horizonLawA K p) / p ^ 2))
        (𝓝[>] 0) (𝓝 ((6 * 1) / (3 * (K : ℝ) + 3))) :=
      (tendsto_const_nhds.mul hgALo_lim).div hRA_lim (by linarith)
    rw [hvalA] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    dsimp only [αLo]
    rw [← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 (ne_of_gt hp))]
  have hβLo_lim : Tendsto βLo (𝓝[>] 0) (𝓝 βK) := by
    have hq : Tendsto (fun p => (6 * (gBLo p / p ^ 2)) / (bayesRisk (horizonLawB K p) / p ^ 2))
        (𝓝[>] 0) (𝓝 ((6 * (5 / 16)) / ((12 * (K : ℝ) - 9) / 4))) :=
      (tendsto_const_nhds.mul hgBLo_lim).div hRB_lim (by linarith)
    rw [hvalB] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    dsimp only [βLo]
    rw [← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 (ne_of_gt hp))]
  have hlo_lim : Tendsto loSeq (𝓝[>] 0) (𝓝 (10 / (21 * (K : ℝ) - 7))) := by
    rw [← htradeoff_val]
    exact (hαLo_lim.mul hβLo_lim).div (hαLo_lim.add hβLo_lim) (ne_of_gt (add_pos hαK_pos hβK_pos))
  let tStar : ℝ := βK / (αK + βK)
  have htStar_spec := max_linear_tradeoff_eq hαK_pos hβK_pos
  have htStar_nn : 0 ≤ tStar := htStar_spec.1
  have htStar_le1 : tStar ≤ 1 := htStar_spec.2.1
  let δStar := horizonTradeoffDecoder hK tStar htStar_nn htStar_le1
  let αHi : ℝ → ℝ := fun p => 6 * gAHi p / bayesRisk (horizonLawA K p)
  let βHi : ℝ → ℝ := fun p => 6 * gBHi p / bayesRisk (horizonLawB K p)
  let errA : ℝ → ℝ := fun p => (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3) / bayesRisk (horizonLawA K p)
  let errB : ℝ → ℝ := fun p => (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3) / bayesRisk (horizonLawB K p)
  let hiSeq : ℝ → ℝ := fun p => max (αHi p * tStar + errA p) (βHi p * (1 - tStar) + errB p)
  have hαHi_lim : Tendsto αHi (𝓝[>] 0) (𝓝 αK) := by
    have hq : Tendsto (fun p => (6 * (gAHi p / p ^ 2)) / (bayesRisk (horizonLawA K p) / p ^ 2))
        (𝓝[>] 0) (𝓝 ((6 * 1) / (3 * (K : ℝ) + 3))) :=
      (tendsto_const_nhds.mul hgAHi_lim).div hRA_lim (by linarith)
    rw [hvalA] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    dsimp only [αHi]
    rw [← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 (ne_of_gt hp))]
  have hβHi_lim : Tendsto βHi (𝓝[>] 0) (𝓝 βK) := by
    have hq : Tendsto (fun p => (6 * (gBHi p / p ^ 2)) / (bayesRisk (horizonLawB K p) / p ^ 2))
        (𝓝[>] 0) (𝓝 ((6 * (5 / 16)) / ((12 * (K : ℝ) - 9) / 4))) :=
      (tendsto_const_nhds.mul hgBHi_lim).div hRB_lim (by linarith)
    rw [hvalB] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    dsimp only [βHi]
    rw [← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 (ne_of_gt hp))]
  have herrA_lim : Tendsto errA (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun p : ℝ => (S_rest.card : ℝ) * tailBoundConst K * p) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ => (S_rest.card : ℝ) * tailBoundConst K * p) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hq := hnum.div hRA_lim (by linarith)
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    dsimp only [errA, Pi.div_apply]
    have hrew : (S_rest.card : ℝ) * tailBoundConst K * p =
        ((S_rest.card : ℝ) * (tailBoundConst K * p ^ 3)) / p ^ 2 := by
      rw [eq_div_iff hp2]; ring
    rw [hrew, div_div_div_cancel_right₀ hp2]
  have herrB_lim : Tendsto errB (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun p : ℝ => (S_rest.card : ℝ) * tailBoundConst K * p) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ => (S_rest.card : ℝ) * tailBoundConst K * p) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hq := hnum.div hRB_lim (by linarith)
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    dsimp only [errB, Pi.div_apply]
    have hrew : (S_rest.card : ℝ) * tailBoundConst K * p =
        ((S_rest.card : ℝ) * (tailBoundConst K * p ^ 3)) / p ^ 2 := by
      rw [eq_div_iff hp2]; ring
    rw [hrew, div_div_div_cancel_right₀ hp2]
  have hhi_lim : Tendsto hiSeq (𝓝[>] 0) (𝓝 (10 / (21 * (K : ℝ) - 7))) := by
    have h1 : Tendsto (fun p => αHi p * tStar + errA p) (𝓝[>] 0) (𝓝 (αK * tStar)) := by
      simpa using (hαHi_lim.mul tendsto_const_nhds).add herrA_lim
    have h2 : Tendsto (fun p => βHi p * (1 - tStar) + errB p) (𝓝[>] 0) (𝓝 (βK * (1 - tStar))) := by
      simpa using (hβHi_lim.mul tendsto_const_nhds).add herrB_lim
    have hmax := h1.max h2
    rw [htStar_spec.2.2, htradeoff_val] at hmax
    exact hmax
  have hev_setup : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      0 < p ∧ ((K : ℝ) + 1) * p ≤ 1 / 2 ∧ p < 1 / 4 ∧
      0 < bayesRisk (horizonLawA K p) ∧ 0 < bayesRisk (horizonLawB K p) ∧
      0 < gALo p ∧ 0 < gBLo p ∧
      tailBoundConst K * p ^ 2 ≤ (1 / 4) * (1 / 2) * (1 / 4) := by
    have hRA_pos : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < bayesRisk (horizonLawA K p) / p ^ 2 :=
      hRA_lim.eventually (lt_mem_nhds (by linarith))
    have hRB_pos : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < bayesRisk (horizonLawB K p) / p ^ 2 :=
      hRB_lim.eventually (lt_mem_nhds (by linarith))
    have hgA_pos : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < gALo p / p ^ 2 :=
      hgALo_lim.eventually (lt_mem_nhds zero_lt_one)
    have hgB_pos : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < gBLo p / p ^ 2 :=
      hgBLo_lim.eventually (lt_mem_nhds (by norm_num))
    have htail : ∀ᶠ p in 𝓝[>] (0 : ℝ), tailBoundConst K * p ^ 2 ≤ (1 / 4) * (1 / 2) * (1 / 4) := by
      have hct : Continuous (fun p : ℝ => tailBoundConst K * p ^ 2) := by fun_prop
      have hc : Tendsto (fun p : ℝ => tailBoundConst K * p ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using hct.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      exact hc.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < (1 / 4) * (1 / 2) * (1 / 4)))
    filter_upwards [hRA_pos, hRB_pos, hgA_pos, hgB_pos, htail,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / (2 * ((K : ℝ) + 1))) (1 / 4))] with
      p hRA hRB hgA hgB htl hp
    have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp.1
    have hpK2 : ((K : ℝ) + 1) * p ≤ 1 / 2 := by
      have h1 : p < 1 / (2 * ((K : ℝ) + 1)) := lt_of_lt_of_le hp.2 (min_le_left _ _)
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))).mp h1; linarith
    have hp4 : p < 1 / 4 := lt_of_lt_of_le hp.2 (min_le_right _ _)
    refine ⟨hp.1, hpK2, hp4, ?_, ?_, ?_, ?_, htl⟩
    · exact (div_pos_iff_of_pos_right hp2).mp hRA
    · exact (div_pos_iff_of_pos_right hp2).mp hRB
    · exact (div_pos_iff_of_pos_right hp2).mp hgA
    · exact (div_pos_iff_of_pos_right hp2).mp hgB
  have hcard_sp : (S_sp.card : ℝ) = 6 := by exact_mod_cast card_boundarySplitRecords hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · -- Lower bound: `loSeq p ≤ horizonMinimaxRelRisk K p`
    filter_upwards [hev_setup] with p ⟨hp0, hpK2, hp4, hRApos, hRBpos, hgApos, hgBpos, _⟩
    unfold horizonMinimaxRelRisk
    refine le_csInf ⟨horizonRelExcessRisk K p δStar, ⟨δStar, rfl⟩⟩ ?_
    rintro _ ⟨δ, rfl⟩
    let tbar : ℝ := (∑ y ∈ S_sp, δ.prob y false) / 6
    have hA_low : αLo p * tbar ≤
        (risk (horizonLawA K p) δ - bayesRisk (horizonLawA K p)) / bayesRisk (horizonLawA K p) := by
      have hsum_le : ∑ y ∈ S_sp, recordExcessRisk (horizonLawA K p) δ y ≤
          risk (horizonLawA K p) δ - bayesRisk (horizonLawA K p) :=
        sum_recordExcessRisk_subset_le _ δ S_sp
      have hsp_le : gALo p * (∑ y ∈ S_sp, δ.prob y false) ≤
          ∑ y ∈ S_sp, recordExcessRisk (horizonLawA K p) δ y := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
        have hm := splitRecord_masses hK (v := p) (le_of_lt hp0) (by linarith) (le_of_lt hp0)
          (by linarith) (Finset.mem_filter.mp hij).2
        have hgap : gALo p ≤ maxClassMass (horizonLawA K p) (splitRecord i j) -
            horizonLawA K p (splitRecord i j) false := by
          have hle : horizonLawA K p (splitRecord i j) true ≤
              maxClassMass (horizonLawA K p) (splitRecord i j) := le_maxClassMass _ _ true
          dsimp only [gALo, horizonLawA] at hle ⊢; linarith [hm.2.1, hm.2.2.1]
        have h1 : gALo p * δ.prob (splitRecord i j) false ≤
            (maxClassMass (horizonLawA K p) (splitRecord i j) -
              horizonLawA K p (splitRecord i j) false) * δ.prob (splitRecord i j) false :=
          mul_le_mul_of_nonneg_right hgap (δ.nonneg _ false)
        exact le_trans h1 (Finset.single_le_sum
          (fun ℓ _ => mul_nonneg (sub_nonneg.mpr (le_maxClassMass _ _ ℓ)) (δ.nonneg _ ℓ))
          (Finset.mem_univ false))
      have heq : αLo p * tbar = gALo p * (∑ y ∈ S_sp, δ.prob y false) / bayesRisk (horizonLawA K p) := by
        dsimp only [αLo, tbar]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (le_trans hsp_le hsum_le) (le_of_lt hRApos)
    have hB_low : βLo p * (1 - tbar) ≤
        (risk (horizonLawB K p) δ - bayesRisk (horizonLawB K p)) / bayesRisk (horizonLawB K p) := by
      have hsum_le : ∑ y ∈ S_sp, recordExcessRisk (horizonLawB K p) δ y ≤
          risk (horizonLawB K p) δ - bayesRisk (horizonLawB K p) :=
        sum_recordExcessRisk_subset_le _ δ S_sp
      have hsum_true : ∑ y ∈ S_sp, δ.prob y true = 6 * (1 - tbar) := by
        have h1 : ∀ y, δ.prob y true = 1 - δ.prob y false := by
          intro y
          have hs := δ.sum_one y
          have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
          rw [hu, Finset.sum_pair (by decide)] at hs
          linarith
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_sp, mul_one]
        dsimp only [tbar]; ring
      have hsp_le : gBLo p * (∑ y ∈ S_sp, δ.prob y true) ≤
          ∑ y ∈ S_sp, recordExcessRisk (horizonLawB K p) δ y := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
        have hm := splitRecord_masses hK (v := 3 / 4) (le_of_lt hp0) (by linarith) (by norm_num)
          (by norm_num) (Finset.mem_filter.mp hij).2
        have hgap : gBLo p ≤ maxClassMass (horizonLawB K p) (splitRecord i j) -
            horizonLawB K p (splitRecord i j) true := by
          have hle : horizonLawB K p (splitRecord i j) false ≤
              maxClassMass (horizonLawB K p) (splitRecord i j) := le_maxClassMass _ _ false
          dsimp only [gBLo, horizonLawB] at hle ⊢; linarith [hm.1, hm.2.2.2]
        have h1 : gBLo p * δ.prob (splitRecord i j) true ≤
            (maxClassMass (horizonLawB K p) (splitRecord i j) -
              horizonLawB K p (splitRecord i j) true) * δ.prob (splitRecord i j) true :=
          mul_le_mul_of_nonneg_right hgap (δ.nonneg _ true)
        exact le_trans h1 (Finset.single_le_sum
          (fun ℓ _ => mul_nonneg (sub_nonneg.mpr (le_maxClassMass _ _ ℓ)) (δ.nonneg _ ℓ))
          (Finset.mem_univ true))
      have heq : βLo p * (1 - tbar) = gBLo p * (∑ y ∈ S_sp, δ.prob y true) / bayesRisk (horizonLawB K p) := by
        rw [hsum_true]; dsimp only [βLo]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (le_trans hsp_le hsum_le) (le_of_lt hRBpos)
    have hα_pos : 0 < αLo p := div_pos (by linarith) hRApos
    have hβ_pos : 0 < βLo p := div_pos (by linarith) hRBpos
    exact le_trans (max_linear_tradeoff_ge hα_pos hβ_pos) (max_le_max hA_low hB_low)
  · -- Upper bound: `horizonMinimaxRelRisk K p ≤ hiSeq p` (attained by `δStar`!)
    filter_upwards [hev_setup] with p ⟨hp0, hpK2, hp4, hRApos, hRBpos, hgApos, hgBpos, htl⟩
    unfold horizonMinimaxRelRisk
    have hbdd : BddBelow (Set.range (horizonRelExcessRisk K p)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨δ, rfl⟩
      exact le_trans (div_nonneg (sub_nonneg.mpr (bayesRisk_le_risk _ δ)) (le_of_lt hRApos))
        (le_max_left _ _)
    refine le_trans (csInf_le hbdd ⟨δStar, rfl⟩) ?_
    have hA_hi : (risk (horizonLawA K p) δStar - bayesRisk (horizonLawA K p)) /
        bayesRisk (horizonLawA K p) ≤ αHi p * tStar + errA p := by
      have hs := horizonTradeoffDecoder_excess_le hK htStar_nn htStar_le1 hp0 hpK2 hp4
        (le_of_lt hp0) (by linarith) htl
      have hsp : ∑ y ∈ S_sp, recordExcessRisk (horizonLawA K p) δStar y ≤ 6 * gAHi p * tStar := by
        calc ∑ y ∈ S_sp, recordExcessRisk (horizonLawA K p) δStar y
            ≤ ∑ _y ∈ S_sp, (gAHi p * tStar) := by
              refine Finset.sum_le_sum fun y hy => ?_
              rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
              have hm := splitRecord_masses hK (v := p) (le_of_lt hp0) (by linarith) (le_of_lt hp0)
                (by linarith) (Finset.mem_filter.mp hij).2
              have htrue_wins : horizonLawA K p (splitRecord i j) false ≤
                  horizonLawA K p (splitRecord i j) true := by
                dsimp only [gALo] at hgApos; dsimp only [horizonLawA]; linarith [hm.2.1, hm.2.2.1]
              have hmax_eq : maxClassMass (horizonLawA K p) (splitRecord i j) =
                  horizonLawA K p (splitRecord i j) true := by
                rw [maxClassMass_bool, max_eq_right htrue_wins]
              unfold recordExcessRisk
              have hu2 : (Finset.univ : Finset Bool) = {false, true} := by decide
              rw [hu2, Finset.sum_pair (by decide), hmax_eq]
              have hpf : δStar.prob (splitRecord i j) false = tStar := by
                simp [δStar, horizonTradeoffDecoder, S_sp, hy]
              have hpt : δStar.prob (splitRecord i j) true = 1 - tStar := by
                simp [δStar, horizonTradeoffDecoder, S_sp, hy]
              rw [hpf, hpt, sub_self, zero_mul, add_zero]
              refine mul_le_mul_of_nonneg_right ?_ htStar_nn
              dsimp only [gAHi, horizonLawA]; linarith [hm.1, hm.2.2.2]
          _ = 6 * gAHi p * tStar := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_sp]; ring
      have heq : αHi p * tStar + errA p =
          (6 * gAHi p * tStar + (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3)) /
          bayesRisk (horizonLawA K p) := by
        dsimp only [αHi, errA]; ring
      rw [heq]
      dsimp only [horizonLawA] at hsp ⊢
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hRApos)
    have hB_hi : (risk (horizonLawB K p) δStar - bayesRisk (horizonLawB K p)) /
        bayesRisk (horizonLawB K p) ≤ βHi p * (1 - tStar) + errB p := by
      have hs := horizonTradeoffDecoder_excess_le hK htStar_nn htStar_le1 hp0 hpK2 hp4
        (v := 3 / 4) (by norm_num) (by norm_num) htl
      have hsp : ∑ y ∈ S_sp, recordExcessRisk (horizonLawB K p) δStar y ≤ 6 * gBHi p * (1 - tStar) := by
        calc ∑ y ∈ S_sp, recordExcessRisk (horizonLawB K p) δStar y
            ≤ ∑ _y ∈ S_sp, (gBHi p * (1 - tStar)) := by
              refine Finset.sum_le_sum fun y hy => ?_
              rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
              have hm := splitRecord_masses hK (v := 3 / 4) (le_of_lt hp0) (by linarith) (by norm_num)
                (by norm_num) (Finset.mem_filter.mp hij).2
              have hfalse_wins : horizonLawB K p (splitRecord i j) true ≤
                  horizonLawB K p (splitRecord i j) false := by
                dsimp only [gBLo] at hgBpos; dsimp only [horizonLawB]; linarith [hm.1, hm.2.2.2]
              have hmax_eq : maxClassMass (horizonLawB K p) (splitRecord i j) =
                  horizonLawB K p (splitRecord i j) false := by
                rw [maxClassMass_bool, max_eq_left hfalse_wins]
              unfold recordExcessRisk
              have hu2 : (Finset.univ : Finset Bool) = {false, true} := by decide
              rw [hu2, Finset.sum_pair (by decide), hmax_eq]
              have hpf : δStar.prob (splitRecord i j) false = tStar := by
                simp [δStar, horizonTradeoffDecoder, S_sp, hy]
              have hpt : δStar.prob (splitRecord i j) true = 1 - tStar := by
                simp [δStar, horizonTradeoffDecoder, S_sp, hy]
              rw [hpf, hpt, sub_self, zero_mul, zero_add]
              refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr htStar_le1)
              dsimp only [gBHi, horizonLawB]; linarith [hm.2.1, hm.2.2.1]
          _ = 6 * gBHi p * (1 - tStar) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_sp]; ring
      have heq : βHi p * (1 - tStar) + errB p =
          (6 * gBHi p * (1 - tStar) + (S_rest.card : ℝ) * (tailBoundConst K * p ^ 3)) /
          bayesRisk (horizonLawB K p) := by
        dsimp only [βHi, errB]; ring
      rw [heq]
      dsimp only [horizonLawB] at hsp ⊢
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hRBpos)
    exact max_le_max hA_hi hB_hi

/-- Concrete evaluations of Theorem 1's minimax limit `10 / (21K - 7)` at `K = 2, 3, 4, 5, 6`
(SI Section A.4): `2/7`, `5/28`, `10/77`, `5/49`, `10/119`. -/
theorem horizon_k_minimax_concrete_values :
    (10 : ℝ) / (21 * 2 - 7) = 2 / 7 ∧
    (10 : ℝ) / (21 * 3 - 7) = 5 / 28 ∧
    (10 : ℝ) / (21 * 4 - 7) = 10 / 77 ∧
    (10 : ℝ) / (21 * 5 - 7) = 5 / 49 ∧
    (10 : ℝ) / (21 * 6 - 7) = 10 / 119 := by
  norm_num

/-! ### 5. End-to-End Theorem 1 on Genuine `WaitingTimeLaw`s with Exact `min_δ` Attainment -/

/-- Bridge lemma: any stationary `WaitingTimeLaw` `W` with rate `p`, dead time `r_1 = ⋯ = r_{K-1} = 0`,
and lag-`K` return `r_K = v` produces the exact same `(K + 1)`-round three-qubit joint mass table
`rep3JointMass` as `rep3JointMass p (deadTimeRet K v)`. -/
lemma rep3JointMass_deadTime_eq {K : ℕ} (W : WaitingTimeLaw) {p v : ℝ}
    (hp : W.rate = p) (h0 : ∀ k, 1 ≤ k → k < K → returnProb W.pmf k = 0)
    (hretK : returnProb W.pmf K = v) :
    rep3JointMass (T := K + 1) W.rate (returnProb W.pmf) =
      rep3JointMass (T := K + 1) p (deadTimeRet K v) := by
  funext y ℓ
  unfold rep3JointMass multiWordProb
  refine Finset.sum_congr rfl fun Z _ => Finset.prod_congr rfl fun i _ => ?_
  rw [hp]
  refine wordProb_congr_lags p (fun k hk1 hkT => ?_) (Z i)
  by_cases hk : k < K
  · rw [h0 k hk1 hk, deadTimeRet_zero v k hk1 hk]
  · have hkeq : k = K := by omega
    rw [hkeq, hretK, deadTimeRet_K K v]

/-- Worst-case relative excess risk across any two `WaitingTimeLaw`s `WA, WB` over `K + 1` rounds. -/
noncomputable def horizonRelExcessRiskOfLaws (K : ℕ) (WA WB : WaitingTimeLaw)
    (δ : RandomizedDecoder (Fin (K + 1) → Fin 2 → Bool) Bool) : ℝ :=
  let JA := rep3JointMass (T := K + 1) WA.rate (returnProb WA.pmf)
  let JB := rep3JointMass (T := K + 1) WB.rate (returnProb WB.pmf)
  max ((risk JA δ - bayesRisk JA) / bayesRisk JA)
      ((risk JB δ - bayesRisk JB) / bayesRisk JB)

/-- Minimax relative excess risk across `WA, WB` over all common randomized decoders `δ`. -/
noncomputable def horizonMinimaxRelRiskOfLaws (K : ℕ) (WA WB : WaitingTimeLaw) : ℝ :=
  sInf (Set.range (horizonRelExcessRiskOfLaws K WA WB))

/-- Exact attainment (`min_δ = inf_δ`) of `horizonMinimaxRelRiskOfLaws` by a randomized decoder. -/
theorem horizon_exists_minimax_decoder (K : ℕ) (WA WB : WaitingTimeLaw) :
    ∃ δ : RandomizedDecoder (Fin (K + 1) → Fin 2 → Bool) Bool,
      (∀ δ', horizonRelExcessRiskOfLaws K WA WB δ ≤ horizonRelExcessRiskOfLaws K WA WB δ') ∧
      horizonRelExcessRiskOfLaws K WA WB δ = horizonMinimaxRelRiskOfLaws K WA WB := by
  let JA := rep3JointMass (T := K + 1) WA.rate (returnProb WA.pmf)
  let JB := rep3JointMass (T := K + 1) WB.rate (returnProb WB.pmf)
  have hcont : Continuous (fun f : (Fin (K + 1) → Fin 2 → Bool) → Bool → ℝ =>
      max (((∑ y, ∑ ℓ, JA y ℓ * (1 - f y ℓ)) - bayesRisk JA) / bayesRisk JA)
          (((∑ y, ∑ ℓ, JB y ℓ * (1 - f y ℓ)) - bayesRisk JB) / bayesRisk JB)) :=
    (((continuous_risk_table JA).sub continuous_const).div_const _).max
      (((continuous_risk_table JB).sub continuous_const).div_const _)
  exact exists_min_over_randomizedDecoders hcont

/-- **Unified Main Theorem 1 (`thm:general_d`, Main Eq. (2)) on genuine `WaitingTimeLaw`s**:
1. **Universal form**: for ANY two families `lawA, lawB : ℝ → WaitingTimeLaw` satisfying
   Theorem 1's hypotheses on `0 < p < 1/(K+1)` (`rate = p`, `r₁ = ⋯ = r_{K-1} = 0`, `r_K(A) = p`,
   `r_K(B) = 3/4`), their `K`-round 3-qubit fault distributions coincide identically, the minimax
   relative excess risk is attained (`min_δ = inf_δ`) at every `p`, and
   `lim_{p → 0⁺} min_δ max_{h ∈ {A, B}} (R_h(δ) - R_h*) / R_h* = 10 / (21K - 7)`.
2. **Constructive existence**: such families `(lawA, lawB)` exist for every `K ≥ 2` via
   `deadTimeWaitingLaw`. -/
theorem horizon_k_theorem1_waitingTimeLaws {K : ℕ} (hK : 2 ≤ K) :
    (∀ (lawA lawB : ℝ → WaitingTimeLaw),
      (∀ p, 0 < p → p < 1 / ((K : ℝ) + 1) →
        (lawA p).rate = p ∧ (lawB p).rate = p ∧
        (∀ k, 1 ≤ k → k < K → returnProb (lawA p).pmf k = 0 ∧ returnProb (lawB p).pmf k = 0) ∧
        returnProb (lawA p).pmf K = p ∧ returnProb (lawB p).pmf K = 3 / 4) →
      (∀ p, 0 < p → p < 1 / ((K : ℝ) + 1) →
        (∀ Z : Fin 3 → Fin K → Bool,
          multiWordProb (lawA p).rate (returnProb (lawA p).pmf) Z =
          multiWordProb (lawB p).rate (returnProb (lawB p).pmf) Z) ∧
        (∃ δ, horizonRelExcessRiskOfLaws K (lawA p) (lawB p) δ =
          horizonMinimaxRelRiskOfLaws K (lawA p) (lawB p))) ∧
      Tendsto (fun p => horizonMinimaxRelRiskOfLaws K (lawA p) (lawB p))
        (𝓝[>] 0) (𝓝 (10 / (21 * (K : ℝ) - 7)))) ∧
    (∃ (lawA lawB : ℝ → WaitingTimeLaw),
      ∀ p, 0 < p → p < 1 / ((K : ℝ) + 1) →
        (lawA p).rate = p ∧ (lawB p).rate = p ∧
        (∀ k, 1 ≤ k → k < K → returnProb (lawA p).pmf k = 0 ∧ returnProb (lawB p).pmf k = 0) ∧
        returnProb (lawA p).pmf K = p ∧ returnProb (lawB p).pmf K = 3 / 4) := by
  classical
  constructor
  · intro lawA lawB hlaws
    constructor
    · intro p hp0 hpK
      rcases hlaws p hp0 hpK with ⟨hrA, hrB, h0, _, _⟩
      rcases horizon_exists_minimax_decoder K (lawA p) (lawB p) with ⟨δ, _, hδ⟩
      refine ⟨fun Z => ?_, ⟨δ, hδ⟩⟩
      rw [hrA, hrB]
      exact multiWordProb_deadTime_horizon_eq p (fun k hk1 hkK => (h0 k hk1 hkK).1)
        (fun k hk1 hkK => (h0 k hk1 hkK).2) Z
    · have hev : (fun p => horizonMinimaxRelRiskOfLaws K (lawA p) (lawB p)) =ᶠ[𝓝[>] (0 : ℝ)]
          horizonMinimaxRelRisk K := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hp
        rcases hlaws p hp.1 hp.2 with ⟨hrA, hrB, h0, hretA, hretB⟩
        have hJA : rep3JointMass (T := K + 1) (lawA p).rate (returnProb (lawA p).pmf) =
            horizonLawA K p :=
          rep3JointMass_deadTime_eq (lawA p) hrA (fun k hk1 hkK => (h0 k hk1 hkK).1) hretA
        have hJB : rep3JointMass (T := K + 1) (lawB p).rate (returnProb (lawB p).pmf) =
            horizonLawB K p :=
          rep3JointMass_deadTime_eq (lawB p) hrB (fun k hk1 hkK => (h0 k hk1 hkK).2) hretB
        unfold horizonMinimaxRelRiskOfLaws horizonRelExcessRiskOfLaws
          horizonMinimaxRelRisk horizonRelExcessRisk
        rw [hJA, hJB]
      exact (horizon_k_minimax_relative_risk hK).congr' hev.symm
  · have hdef : 0 < (1 / (2 * ((K : ℝ) + 1)) : ℝ) := by positivity
    have hdefK : (1 / (2 * ((K : ℝ) + 1)) : ℝ) < 1 / ((K : ℝ) + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) K]
    let fallback : WaitingTimeLaw :=
      deadTimeWaitingLaw hK hdef hdefK (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    let lawA : ℝ → WaitingTimeLaw := fun p =>
      if h : 0 < p ∧ p < 1 / ((K : ℝ) + 1) then
        have hp1 : p < 1 := by
          have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
          have hlt : p * ((K : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp h.2
          nlinarith
        deadTimeWaitingLaw hK h.1 h.2 (le_of_lt h.1) hp1
      else fallback
    let lawB : ℝ → WaitingTimeLaw := fun p =>
      if h : 0 < p ∧ p < 1 / ((K : ℝ) + 1) then
        deadTimeWaitingLaw hK h.1 h.2 (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
      else fallback
    refine ⟨lawA, lawB, fun p hp0 hpK => ?_⟩
    have hp1 : p < 1 := by
      have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
      have hlt : p * ((K : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hpK
      nlinarith
    have hA_eq : lawA p = deadTimeWaitingLaw hK hp0 hpK (le_of_lt hp0) hp1 := by
      simp only [lawA, hp0, hpK, and_self, ↓reduceDIte]
    have hB_eq : lawB p = deadTimeWaitingLaw hK hp0 hpK (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1) := by
      simp only [lawB, hp0, hpK, and_self, ↓reduceDIte]
    have hretA := deadTimeWaitingLaw_returnProb hK hp0 hpK (le_of_lt hp0) hp1
    have hretB := deadTimeWaitingLaw_returnProb hK hp0 hpK (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)
    rw [hA_eq, hB_eq]
    exact ⟨deadTimeWaitingLaw_rate hK hp0 hpK _ _, deadTimeWaitingLaw_rate hK hp0 hpK _ _,
      fun k hk1 hkK => ⟨hretA.1 k hk1 hkK, hretB.1 k hk1 hkK⟩, hretA.2, hretB.2⟩

end RenewalQEC
