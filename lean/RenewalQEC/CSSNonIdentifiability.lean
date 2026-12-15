import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Quotient
import Mathlib.Topology.Order.IntermediateValue
import RenewalQEC.MathlibExt.RenewalProcess

/-!
# Universal Horizon-Dependent Reversal for Arbitrary-Rate CSS Codes (Main Theorem 2)

This file formalizes **Main Theorem 2** (`thm:css_universal`, Main Eq. (3), SI Section A.3
`supp:note8`) from *Temporal fault memory and the limits of local noise calibration in quantum
error correction*.

## Mathematical content

Consider any CSS quantum error-correcting code `C` on `n` physical qubits with `Z`-check matrix
`H_Z` (`r` rows), `X`-stabilizer group `S_X ⊆ ker H_Z` (`H_X H_Zᵀ = 0 mod 2`), encoding `k ≥ 1`
logical qubits, with:
* odd `X`-distance `d_X = 2m + 1 ≥ 3` (`m ≥ 1`), and
* no weight-1 `X`-stabilizers.

For any minimum-weight nontrivial `X`-logical operator `Lbar ∈ ker H_Z \ S_X` (`|Lbar| = 2m + 1`),
any partition `Lbar = S₁ ⊔ S₂ ⊔ R` with `|S₁| = |R| = m` and `|S₂| = 1`, and any calibration
horizon `K ≥ 2`, consider the separated `(K + 1)`-round ideal syndrome record
`y = (H_Z e_{S₁}, 0^{K-1}, H_Z e_{S₂})`.

Under independent stationary renewal `X`-faults with `K`-round dead time (`r₁ = ⋯ = r_{K-1} = 0`,
`r_K = v`), all `2^k` logical coset masses `W_ℓ(p, v)` satisfy uniformly over `v ∈ [0, 1]`:
1. **Interior faults are subleading**: every compatible history with any nonempty interior fault
   has probability `O(p^{m+2})`.
2. **Reference class `0`**: `N₀ ≥ 1` and `W_0(p, v) = N₀ p^{m+1} (1 - v)^{m+1} + O(p^{m+2})`.
3. **Reduction to two competing classes**: every minimum-union nontrivial pair has
   `|A ∪ B| = m + 1`, `|A ∩ B| = 1`, `|A ∆ B| = m`, and lies in the unique coset `ℓ(Lbar)`. Hence
   `N_{ℓ(Lbar)} ≥ 1`, `W_{ℓ(Lbar)}(p, v) = N_{ℓ(Lbar)} p^{m+1} v (1 - v)^m + O(p^{m+2})`, and
   `N_ℓ = 0`, `W_ℓ(p, v) = O(p^{m+2})` for all `ℓ ∉ {0, ℓ(Lbar)}`.
4. **Unique finite-rate crossing & endpoint separation**: on any compact interval
   `[ε, 1 - ε] ⊂ (0, 1)` containing `v_* = N₀ / (N₀ + N_{ℓ(Lbar)})` in its interior, for all
   sufficiently small `p > 0` there is a unique crossing `v_burst(p) ∈ (ε, 1 - ε)` with
   `v_burst(p) = v_* + O(p)` (`v_burst(p) → v_*` as `p → 0⁺`), class `0` uniquely optimal below
   `v_burst(p)`, class `ℓ(Lbar)` uniquely optimal above `v_burst(p)`, and an exact tie at
   `v_burst(p)` strictly above all other `2^k - 2` classes. Moreover, for `v_A = p` and any fixed
   `v_B ∈ (v_*, 1)`, the two dead-time renewal laws share the exact same `K`-round distribution
   yet have distinct uniquely optimal recoveries (`0` vs `ℓ(Lbar)`) for all sufficiently small `p`.
-/

open scoped BigOperators Topology
open Filter

namespace RenewalQEC

/-! ### 1. Elementary `Finset` / `𝔽₂ⁿ` symmetric-difference toolkit -/

section SymmDiffLemmas

variable {α : Type*} [DecidableEq α]

lemma card_symmDiff_add_two_mul_inter (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hdef : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  rw [hdef, Finset.card_union_of_disjoint hdisj]
  omega

lemma two_mul_card_union_eq (A B : Finset α) :
    2 * (A ∪ B).card = A.card + B.card + (symmDiff A B).card := by
  have hu := Finset.card_union_add_card_inter A B
  have hs := card_symmDiff_add_two_mul_inter A B
  omega

lemma card_union_eq_symmDiff_add_inter (A B : Finset α) :
    (A ∪ B).card = (symmDiff A B).card + (A ∩ B).card := by
  have hu := Finset.card_union_add_card_inter A B
  have hs := card_symmDiff_add_two_mul_inter A B
  omega

lemma card_symmDiff_le_add (A B : Finset α) :
    (symmDiff A B).card ≤ A.card + B.card := by
  have hs := card_symmDiff_add_two_mul_inter A B
  omega

lemma card_le_card_symmDiff_add (A B : Finset α) :
    A.card ≤ (symmDiff A B).card + B.card := by
  have h := card_symmDiff_le_add (symmDiff A B) B
  rwa [symmDiff_symmDiff_cancel_right] at h

lemma symmDiff_inter_distrib_right (A B C : Finset α) :
    (symmDiff A B) ∩ C = symmDiff (A ∩ C) (B ∩ C) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

lemma symmDiff_eq_union_of_disjoint {A B : Finset α} (h : Disjoint A B) :
    symmDiff A B = A ∪ B := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  constructor
  · rintro (⟨hA, _⟩ | ⟨hB, _⟩)
    · exact Or.inl hA
    · exact Or.inr hB
  · rintro (hA | hB)
    · exact Or.inl ⟨hA, Finset.disjoint_left.mp h hA⟩
    · exact Or.inr ⟨hB, Finset.disjoint_right.mp h hB⟩

lemma symmDiff_empty_left (A : Finset α) : symmDiff ∅ A = A := bot_symmDiff A
lemma symmDiff_empty_right (A : Finset α) : symmDiff A ∅ = A := symmDiff_bot A
lemma symmDiff_self_empty (A : Finset α) : symmDiff A A = ∅ := symmDiff_self A

lemma card_symmDiff_mod_two (A B : Finset α) :
    (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  have hs := card_symmDiff_add_two_mul_inter A B
  omega

/-- Iterated `𝔽₂`-sum (symmetric difference) of a family of subsets of `Fin n`. -/
def totalSymmDiff {ι : Type*} {n : ℕ} [DecidableEq ι]
    (s : Finset ι) (f : ι → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun q => (s.filter fun t => q ∈ f t).card % 2 = 1

lemma totalSymmDiff_empty {ι : Type*} {n : ℕ} [DecidableEq ι]
    (f : ι → Finset (Fin n)) :
    totalSymmDiff (∅ : Finset ι) f = ∅ := by
  ext q; simp [totalSymmDiff]

lemma totalSymmDiff_insert {ι : Type*} {n : ℕ} [DecidableEq ι]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (f : ι → Finset (Fin n)) :
    totalSymmDiff (insert a s) f = symmDiff (f a) (totalSymmDiff s f) := by
  ext q
  simp only [totalSymmDiff, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfilt : (insert a s).filter (fun t => q ∈ f t) =
      if q ∈ f a then insert a (s.filter fun t => q ∈ f t) else s.filter fun t => q ∈ f t :=
    Finset.filter_insert _ _ _
  have hanot : a ∉ s.filter (fun t => q ∈ f t) := fun h => ha (Finset.mem_filter.mp h).1
  rw [hfilt]
  by_cases hqa : q ∈ f a
  · rw [if_pos hqa, Finset.card_insert_of_notMem hanot]
    simp only [hqa, true_and, not_true_eq_false, and_false, or_false]
    omega
  · rw [if_neg hqa]
    simp only [hqa, false_and, not_false_eq_true, and_true, false_or]

end SymmDiffLemmas

/-! ### 2. Arbitrary-rate CSS codes and logical quotient classes -/

/-- A CSS quantum error-correcting code on `n` physical qubits with `r` `Z`-type parity checks
and `X`-stabilizer group `stabX ⊆ ker H_Z`, odd `X`-distance `d_X = 2 * halfDist + 1 ≥ 3`,
no weight-1 `X`-stabilizers, and a minimum-weight nontrivial `X`-logical operator `minLogical`.
The number of logical qubits `k ≥ 1` is arbitrary. -/
structure CSSCode (n r : ℕ) where
  checkZ : Fin r → Finset (Fin n)
  stabX : Finset (Finset (Fin n))
  empty_mem_stabX : ∅ ∈ stabX
  symmDiff_mem_stabX : ∀ s₁ ∈ stabX, ∀ s₂ ∈ stabX, symmDiff s₁ s₂ ∈ stabX
  stabX_subset_ker : ∀ s ∈ stabX, ∀ j : Fin r, (s ∩ checkZ j).card % 2 = 0
  no_weight_one_stab : ∀ s ∈ stabX, s.card ≠ 1
  halfDist : ℕ
  halfDist_pos : 1 ≤ halfDist
  dist_le : ∀ c : Finset (Fin n),
    (∀ j : Fin r, (c ∩ checkZ j).card % 2 = 0) → c ∉ stabX → 2 * halfDist + 1 ≤ c.card
  minLogical : Finset (Fin n)
  minLogical_inKer : ∀ j : Fin r, (minLogical ∩ checkZ j).card % 2 = 0
  minLogical_not_mem_stabX : minLogical ∉ stabX
  minLogical_card : minLogical.card = 2 * halfDist + 1

namespace CSSCode

variable {n r : ℕ} (C : CSSCode n r)

/-- `X`-distance `d_X = 2m + 1`. -/
def distX : ℕ := 2 * C.halfDist + 1

/-- Ideal `Z`-check syndrome `H_Z e ∈ 𝔽₂ʳ` of an `X`-error support `e ⊆ Fin n`. -/
def syndrome (e : Finset (Fin n)) : Fin r → Bool :=
  fun j => decide ((e ∩ C.checkZ j).card % 2 = 1)

/-- Kernel membership `e ∈ ker H_Z`. -/
def inKer (e : Finset (Fin n)) : Prop :=
  ∀ j : Fin r, (e ∩ C.checkZ j).card % 2 = 0

instance : DecidablePred C.inKer := fun _ => inferInstanceAs (Decidable (∀ _, _))

lemma inKer_iff_syndrome_zero (e : Finset (Fin n)) :
    C.inKer e ↔ C.syndrome e = fun _ => false := by
  constructor
  · intro h; funext j; simp [syndrome, h j]
  · intro h j
    have hj := congrFun h j
    simp only [syndrome, decide_eq_false_iff_not] at hj
    omega

lemma inKer_empty : C.inKer ∅ := fun j => by simp

lemma inKer_symmDiff {e₁ e₂ : Finset (Fin n)} (h₁ : C.inKer e₁) (h₂ : C.inKer e₂) :
    C.inKer (symmDiff e₁ e₂) := by
  intro j
  rw [symmDiff_inter_distrib_right, card_symmDiff_mod_two, Nat.add_mod, h₁ j, h₂ j]

lemma syndrome_symmDiff (e₁ e₂ : Finset (Fin n)) :
    C.syndrome (symmDiff e₁ e₂) = fun j => xor (C.syndrome e₁ j) (C.syndrome e₂ j) := by
  funext j
  simp only [syndrome, symmDiff_inter_distrib_right, card_symmDiff_mod_two]
  have h1 := Nat.mod_two_eq_zero_or_one (e₁ ∩ C.checkZ j).card
  have h2 := Nat.mod_two_eq_zero_or_one (e₂ ∩ C.checkZ j).card
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [Nat.add_mod, h1, h2]

lemma syndrome_eq_iff_symmDiff_inKer (e₁ e₂ : Finset (Fin n)) :
    C.syndrome e₁ = C.syndrome e₂ ↔ C.inKer (symmDiff e₁ e₂) := by
  rw [C.inKer_iff_syndrome_zero, C.syndrome_symmDiff]
  constructor
  · intro h; funext j; rw [congrFun h j]; cases C.syndrome e₂ j <;> rfl
  · intro h; funext j
    have hj := congrFun h j
    cases h1 : C.syndrome e₁ j <;> cases h2 : C.syndrome e₂ j <;> simp_all

lemma totalSymmDiff_inKer {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset (Fin n)) (hf : ∀ t ∈ s, C.inKer (f t)) :
    C.inKer (totalSymmDiff s f) := by
  induction s using Finset.induction_on with
  | empty => rw [totalSymmDiff_empty]; exact C.inKer_empty
  | insert a t hat ih =>
    rw [totalSymmDiff_insert hat]
    exact C.inKer_symmDiff (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma totalSymmDiff_mem_stabX {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset (Fin n)) (hf : ∀ t ∈ s, f t ∈ C.stabX) :
    totalSymmDiff s f ∈ C.stabX := by
  induction s using Finset.induction_on with
  | empty => rw [totalSymmDiff_empty]; exact C.empty_mem_stabX
  | insert a t hat ih =>
    rw [totalSymmDiff_insert hat]
    exact C.symmDiff_mem_stabX _ (hf a (Finset.mem_insert_self a t)) _
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- No element of `ker H_Z` (stabilizer or nontrivial logical) has Hamming weight 1. -/
lemma no_weight_one_ker {c : Finset (Fin n)} (hc : C.inKer c) : c.card ≠ 1 := by
  by_cases hs : c ∈ C.stabX
  · exact C.no_weight_one_stab c hs
  · have hd := C.dist_le c hc hs
    have hm := C.halfDist_pos
    omega

/-- Elements of `ker H_Z`. -/
abbrev KerElem : Type := { c : Finset (Fin n) // C.inKer c }

/-- Logical equivalence modulo the `X`-stabilizer group `S_X`. -/
def logicalSetoid : Setoid C.KerElem where
  r c₁ c₂ := symmDiff c₁.1 c₂.1 ∈ C.stabX
  iseqv :=
    { refl := fun c => by rw [symmDiff_self_empty]; exact C.empty_mem_stabX
      symm := fun h => by rwa [symmDiff_comm]
      trans := fun {c₁ c₂ c₃} h12 h23 => by
        have heq : symmDiff c₁.1 c₃.1 = symmDiff (symmDiff c₁.1 c₂.1) (symmDiff c₂.1 c₃.1) := by
          rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
        rw [heq]
        exact C.symmDiff_mem_stabX _ h12 _ h23 }

instance : DecidableRel C.logicalSetoid.r :=
  fun c₁ c₂ => inferInstanceAs (Decidable (symmDiff c₁.1 c₂.1 ∈ C.stabX))

/-- Logical `X`-coset space `ker H_Z / S_X ≅ 𝔽₂ᵏ` (for arbitrary `k ≥ 1`). -/
abbrev LogicalClass : Type := Quotient C.logicalSetoid

noncomputable instance : Fintype C.LogicalClass := Quotient.fintype C.logicalSetoid
instance : DecidableEq C.LogicalClass := Quotient.decidableEq

/-- Quotient projection `ker H_Z → ker H_Z / S_X`. -/
def classOf (c : Finset (Fin n)) (hc : C.inKer c) : C.LogicalClass :=
  Quotient.mk C.logicalSetoid ⟨c, hc⟩

/-- Trivial (reference) logical class `0 = [∅]`. -/
def zeroClass : C.LogicalClass := C.classOf ∅ C.inKer_empty

/-- Logical class `ℓ(Lbar)` of the chosen minimum-weight logical operator `Lbar`. -/
def barLClass : C.LogicalClass := C.classOf C.minLogical C.minLogical_inKer

lemma classOf_eq_iff {c₁ c₂ : Finset (Fin n)} (h₁ : C.inKer c₁) (h₂ : C.inKer c₂) :
    C.classOf c₁ h₁ = C.classOf c₂ h₂ ↔ symmDiff c₁ c₂ ∈ C.stabX :=
  Quotient.eq (r := C.logicalSetoid)

lemma classOf_eq_zeroClass_iff {c : Finset (Fin n)} (hc : C.inKer c) :
    C.classOf c hc = C.zeroClass ↔ c ∈ C.stabX := by
  rw [zeroClass, classOf_eq_iff, symmDiff_empty_right]

lemma barLClass_ne_zeroClass : C.barLClass ≠ C.zeroClass := by
  intro h
  exact C.minLogical_not_mem_stabX ((C.classOf_eq_zeroClass_iff C.minLogical_inKer).mp h)

lemma card_ge_dist_of_class_ne_zero {c : Finset (Fin n)} (hc : C.inKer c)
    (hne : C.classOf c hc ≠ C.zeroClass) : 2 * C.halfDist + 1 ≤ c.card :=
  C.dist_le c hc ((C.classOf_eq_zeroClass_iff hc).not.mp hne)

lemma mem_stabX_of_inKer_of_card_lt {c : Finset (Fin n)} (hc : C.inKer c)
    (hlt : c.card < 2 * C.halfDist + 1) : c ∈ C.stabX := by
  by_contra hnot
  have := C.dist_le c hc hnot
  omega

/-- A partition `Lbar = S₁ ⊔ S₂ ⊔ R` of `C.minLogical` with `|S₁| = |R| = m` and `|S₂| = 1`. -/
structure WitnessPartition where
  S₁ : Finset (Fin n)
  S₂ : Finset (Fin n)
  R : Finset (Fin n)
  card_S₁ : S₁.card = C.halfDist
  card_S₂ : S₂.card = 1
  card_R : R.card = C.halfDist
  disj_12 : Disjoint S₁ S₂
  disj_1R : Disjoint S₁ R
  disj_2R : Disjoint S₂ R
  union_eq : S₁ ∪ S₂ ∪ R = C.minLogical

/-- Every admissible CSS code admits a witness partition `(S₁, S₂, R)` of `C.minLogical`. -/
theorem exists_witnessPartition : Nonempty C.WitnessPartition := by
  have hm_le : C.halfDist ≤ C.minLogical.card := by rw [C.minLogical_card]; omega
  rcases Finset.exists_subset_card_eq hm_le with ⟨S₁, hS1sub, hS1card⟩
  have hrem1 : (C.minLogical \ S₁).card = C.halfDist + 1 := by
    rw [Finset.card_sdiff_of_subset hS1sub, C.minLogical_card, hS1card]; omega
  rcases Finset.exists_subset_card_eq (by omega : 1 ≤ (C.minLogical \ S₁).card) with ⟨S₂, hS2sub, hS2card⟩
  let R := (C.minLogical \ S₁) \ S₂
  have hRcard : R.card = C.halfDist := by
    dsimp only [R]; rw [Finset.card_sdiff_of_subset hS2sub, hrem1, hS2card]; omega
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_sdiff.mono_right hS2sub
  have hd1R : Disjoint S₁ R :=
    Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
  have hd2R : Disjoint S₂ R := Finset.disjoint_sdiff
  have hunion : S₁ ∪ S₂ ∪ R = C.minLogical := by
    dsimp only [R]
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hS2sub, Finset.union_sdiff_of_subset hS1sub]
  exact ⟨⟨S₁, S₂, R, hS1card, hS2card, hRcard, hd12, hd1R, hd2R, hunion⟩⟩

end CSSCode

/-! ### 3. Dead-time trajectories, witness syndrome record, and exact class masses -/

/-- Spatial fault support in round `t` of an `n`-qubit, `T`-round fault trajectory `Z`. -/
def roundSupp {n T : ℕ} (Z : Fin n → Fin T → Bool) (t : Fin T) : Finset (Fin n) :=
  Finset.univ.filter fun q => Z q t = true

/-- Ideal `(T)`-round syndrome record of trajectory `Z` on CSS code `C`. -/
def cssSyndromeRecord {n r T : ℕ} (C : CSSCode n r) (Z : Fin n → Fin T → Bool) :
    Fin T → Fin r → Bool :=
  fun t => C.syndrome (roundSupp Z t)

/-- Terminal accumulated `X`-error support across all `T` rounds (XOR over time per qubit). -/
def terminalErr {n T : ℕ} (Z : Fin n → Fin T → Bool) : Finset (Fin n) :=
  totalSymmDiff (Finset.univ : Finset (Fin T)) (roundSupp Z)

/-- Relative logical class of trajectory `Z` with respect to a reference correction `ref`,
returning `some ℓ` whenever `terminalErr Z ∆ ref ∈ ker H_Z` and `none` otherwise. -/
def cssTrajClass {n r T : ℕ} (C : CSSCode n r) (ref : Finset (Fin n))
    (Z : Fin n → Fin T → Bool) : Option C.LogicalClass :=
  if h : C.inKer (symmDiff (terminalErr Z) ref) then some (C.classOf _ h) else none

/-- Separated `(K + 1)`-round witness syndrome record `y = (H_Z e_{S₁}, 0^{K-1}, H_Z e_{S₂})`. -/
def witnessRecord {n r : ℕ} {C : CSSCode n r} (P : C.WitnessPartition) (K : ℕ) :
    Fin (K + 1) → Fin r → Bool :=
  fun t =>
    if t = 0 then C.syndrome P.S₁
    else if t = Fin.last K then C.syndrome P.S₂
    else fun _ => false

/-- Dead-time return-probability sequence `r_1 = ⋯ = r_{K-1} = 0`, `r_K = v`. -/
def cssDeadTimeRet (K : ℕ) (v : ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then 1 else if k = K then v else 0

lemma cssDeadTimeRet_zero (K : ℕ) (v : ℝ) :
    ∀ k, 1 ≤ k → k < K → cssDeadTimeRet K v k = 0 := by
  intro k hk1 hkK
  simp [cssDeadTimeRet, show k ≠ 0 by omega, show k ≠ K by omega]

lemma cssDeadTimeRet_K {K : ℕ} (hK : 2 ≤ K) (v : ℝ) :
    cssDeadTimeRet K v K = v := by
  simp [cssDeadTimeRet, show K ≠ 0 by omega]

/-- Interior rounds `{1, ..., K - 1}` of a `(K + 1)`-round window. -/
def interiorRounds (K : ℕ) : Finset (Fin (K + 1)) :=
  Finset.univ.filter fun t => t ≠ 0 ∧ t ≠ Fin.last K

/-- Exact joint probability `W_ℓ(p, v)` of the witness syndrome record `y` and terminal logical
coset `ℓ ∈ ker H_Z / S_X` (relative to the reference correction `S₁ ∪ S₂`), summed over ALL
`2^{n(K+1)}` fault trajectories `Z`. -/
def cssWitnessMass {n r : ℕ} (C : CSSCode n r) (P : C.WitnessPartition) (K : ℕ)
    (p v : ℝ) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
      cssSyndromeRecord C Z = witnessRecord P K ∧
      cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ),
    multiWordProb p (cssDeadTimeRet K v) Z

/-- Exact joint probability `W_ℓ(W)` of the witness syndrome record `y` and terminal logical coset
`ℓ ∈ ker H_Z / S_X` under any stationary renewal `WaitingTimeLaw` `W`. -/
noncomputable def cssWitnessMassOfLaw {n r : ℕ} (C : CSSCode n r) (P : C.WitnessPartition) (K : ℕ)
    (W : WaitingTimeLaw) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
      cssSyndromeRecord C Z = witnessRecord P K ∧
      cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ),
    multiWordProb W.rate (returnProb W.pmf) Z

/-- Exact `T`-round ideal CSS syndrome distribution induced by a stationary `WaitingTimeLaw` `W`. -/
noncomputable def cssSyndromeDistOfLaw {n r T : ℕ} (C : CSSCode n r)
    (W : WaitingTimeLaw) (y : Fin T → Fin r → Bool) : ℝ :=
  ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin T → Bool => cssSyndromeRecord C Z = y),
    multiWordProb W.rate (returnProb W.pmf) Z

/-- Bridge lemma: any stationary `WaitingTimeLaw` `W` with rate `p`, dead time `r_1 = ⋯ = r_{K-1} = 0`,
and lag-`K` return `r_K = v` induces the exact same `(K + 1)`-round `n`-qubit trajectory distribution
as `multiWordProb p (cssDeadTimeRet K v)`. -/
lemma multiWordProb_deadTime_eq_cssDeadTimeRet {n K : ℕ} (hK : 2 ≤ K) (W : WaitingTimeLaw)
    {p v : ℝ} (hp : W.rate = p)
    (h0 : ∀ k, 1 ≤ k → k < K → returnProb W.pmf k = 0)
    (hretK : returnProb W.pmf K = v)
    (Z : Fin n → Fin (K + 1) → Bool) :
    multiWordProb W.rate (returnProb W.pmf) Z = multiWordProb p (cssDeadTimeRet K v) Z := by
  unfold multiWordProb
  rw [hp]
  refine Finset.prod_congr rfl fun q _ => ?_
  refine wordProb_congr_lags p (fun k hk1 hkT => ?_) (Z q)
  by_cases hk : k < K
  · rw [h0 k hk1 hk, cssDeadTimeRet_zero K v k hk1 hk]
  · have hkeq : k = K := by omega
    subst hkeq
    rw [hretK, cssDeadTimeRet_K hK v]

/-- Bridge lemma for witness-record logical-coset masses under any dead-time `WaitingTimeLaw`. -/
lemma cssWitnessMassOfLaw_deadTime {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)
    (hK : 2 ≤ K) (W : WaitingTimeLaw) {p v : ℝ} (hp : W.rate = p)
    (h0 : ∀ k, 1 ≤ k → k < K → returnProb W.pmf k = 0)
    (hretK : returnProb W.pmf K = v) (ℓ : C.LogicalClass) :
    cssWitnessMassOfLaw C P K W ℓ = cssWitnessMass C P K p v ℓ := by
  unfold cssWitnessMassOfLaw cssWitnessMass
  exact Finset.sum_congr rfl fun Z _ =>
    multiWordProb_deadTime_eq_cssDeadTimeRet hK W hp h0 hretK Z

/-- Exact `K`-round CSS syndrome distribution coincidence for any two dead-time `WaitingTimeLaw`s
of common rate `p`. -/
lemma cssSyndromeDistOfLaw_deadTime_horizon_eq {n r K : ℕ} (C : CSSCode n r)
    (W₁ W₂ : WaitingTimeLaw) {p : ℝ} (hp1 : W₁.rate = p) (hp2 : W₂.rate = p)
    (h0₁ : ∀ k, 1 ≤ k → k < K → returnProb W₁.pmf k = 0)
    (h0₂ : ∀ k, 1 ≤ k → k < K → returnProb W₂.pmf k = 0)
    (y : Fin K → Fin r → Bool) :
    cssSyndromeDistOfLaw C W₁ y = cssSyndromeDistOfLaw C W₂ y := by
  unfold cssSyndromeDistOfLaw
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [hp1, hp2]
  exact multiWordProb_deadTime_horizon_eq p h0₁ h0₂ Z

/-- A single-site `(K + 1)`-round word is dead-time admissible iff its support is `∅`, a singleton,
or `{0, Fin.last K}`. -/
def isCSSDeadTimeWord {K : ℕ} (z : Fin (K + 1) → Bool) : Prop :=
  wordSupport z = ∅ ∨ (wordSupport z).card = 1 ∨ wordSupport z = {0, Fin.last K}

instance {K : ℕ} : DecidablePred (@isCSSDeadTimeWord K) := fun _ =>
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- A multi-qubit trajectory is dead-time admissible iff every qubit word is dead-time admissible. -/
def isCSSDeadTimeTraj {n K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) : Prop :=
  ∀ q : Fin n, isCSSDeadTimeWord (Z q)

instance {n K : ℕ} : DecidablePred (@isCSSDeadTimeTraj n K) := fun _ =>
  inferInstanceAs (Decidable (∀ _, _))

lemma wordProb_cssDeadTime_eq_zero_of_not_adm {K : ℕ} (hK : 2 ≤ K) (p v : ℝ)
    {z : Fin (K + 1) → Bool} (hnot : ¬ isCSSDeadTimeWord z) :
    wordProb p (cssDeadTimeRet K v) z = 0 := by
  rw [wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v)]
  dsimp only
  unfold isCSSDeadTimeWord at hnot
  push Not at hnot
  rcases hnot with ⟨hne0, hne1, hnebd⟩
  have hnot_bd1 : ¬(wordSupport z = {0} ∨ wordSupport z = {Fin.last K}) := by
    rintro (h | h) <;> (rw [h] at hne1; exact hne1 (Finset.card_singleton _))
  rw [if_neg hne0.ne_empty, if_neg hnot_bd1, if_neg hne1, if_neg hnebd]

lemma multiWordProb_cssDeadTime_eq_zero_of_not_adm {n K : ℕ} (hK : 2 ≤ K) (p v : ℝ)
    {Z : Fin n → Fin (K + 1) → Bool} (hnot : ¬ isCSSDeadTimeTraj Z) :
    multiWordProb p (cssDeadTimeRet K v) Z = 0 := by
  unfold isCSSDeadTimeTraj at hnot
  push Not at hnot
  rcases hnot with ⟨q, hq⟩
  exact Finset.prod_eq_zero (Finset.mem_univ q) (wordProb_cssDeadTime_eq_zero_of_not_adm hK p v hq)

lemma wordProb_cssDeadTime_nonneg {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (z : Fin (K + 1) → Bool) :
    0 ≤ wordProb p (cssDeadTimeRet K v) z := by
  rw [wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v)]
  dsimp only
  split_ifs
  · nlinarith
  · exact mul_nonneg hp0 (sub_nonneg.mpr hv1)
  · exact hp0
  · exact mul_nonneg hp0 hv0
  · exact le_rfl

lemma multiWordProb_cssDeadTime_nonneg {n K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (Z : Fin n → Fin (K + 1) → Bool) :
    0 ≤ multiWordProb p (cssDeadTimeRet K v) Z :=
  Finset.prod_nonneg fun q _ => wordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 (Z q)

/-- Exact trajectory probability factorization for every dead-time admissible trajectory `Z`
(SI Section A.5, Eq. (S16)):
`P(Z) = p^(|A ∪ B| + ∑_{t} |I_t|) * (1 - (K+1)p + pv)^(n - |A ∪ B| - ∑_{t} |I_t|) * (1 - v)^(|A ∆ B|) * v^(|A ∩ B|)`. -/
theorem multiWordProb_cssDeadTime_exact {n K : ℕ} (hK : 2 ≤ K) (p v : ℝ)
    {Z : Fin n → Fin (K + 1) → Bool} (hadm : isCSSDeadTimeTraj Z) :
    let A := roundSupp Z 0
    let B := roundSupp Z (Fin.last K)
    let intWeight := ∑ t ∈ interiorRounds K, (roundSupp Z t).card
    (∀ t ∈ interiorRounds K, Disjoint (A ∪ B) (roundSupp Z t)) ∧
    (∀ t₁ ∈ interiorRounds K, ∀ t₂ ∈ interiorRounds K, t₁ ≠ t₂ →
      Disjoint (roundSupp Z t₁) (roundSupp Z t₂)) ∧
    (A ∪ B).card + intWeight ≤ n ∧
    multiWordProb p (cssDeadTimeRet K v) Z =
      p ^ ((A ∪ B).card + intWeight) *
      (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - ((A ∪ B).card + intWeight)) *
      (1 - v) ^ (symmDiff A B).card *
      v ^ (A ∩ B).card := by
  dsimp only
  set A := roundSupp Z 0
  set B := roundSupp Z (Fin.last K)
  set intSet := (interiorRounds K).biUnion (roundSupp Z)
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  -- Helper: any qubit `q` with an interior fault at `t` has `wordSupport (Z q) = {t}`.
  have hint_single : ∀ (q : Fin n) (t : Fin (K + 1)), t ∈ interiorRounds K → q ∈ roundSupp Z t →
      wordSupport (Z q) = {t} := by
    intro q t ht hqt
    have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
    have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
    have hmem : t ∈ wordSupport (Z q) := by
      simpa [wordSupport, roundSupp] using hqt
    rcases hadm q with h0 | h1 | hbd
    · rw [h0] at hmem; simp at hmem
    · rcases Finset.card_eq_one.mp h1 with ⟨s, hs⟩
      rw [hs] at hmem
      rw [hs, Finset.mem_singleton.mp hmem]
    · rw [hbd] at hmem; simp [ht0, htL] at hmem
  have hdisj_AB_int : ∀ t ∈ interiorRounds K, Disjoint (A ∪ B) (roundSupp Z t) := by
    intro t ht
    rw [Finset.disjoint_left]
    intro q hqAB hqt
    have hs := hint_single q t ht hqt
    have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
    have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
    rcases Finset.mem_union.mp hqAB with hqA | hqB
    · have hmem : (0 : Fin (K + 1)) ∈ wordSupport (Z q) := by simpa [wordSupport, A, roundSupp] using hqA
      rw [hs] at hmem; exact ht0 (Finset.mem_singleton.mp hmem).symm
    · have hmem : Fin.last K ∈ wordSupport (Z q) := by simpa [wordSupport, B, roundSupp] using hqB
      rw [hs] at hmem; exact htL (Finset.mem_singleton.mp hmem).symm
  have hdisj_int_int : ∀ t₁ ∈ interiorRounds K, ∀ t₂ ∈ interiorRounds K, t₁ ≠ t₂ →
      Disjoint (roundSupp Z t₁) (roundSupp Z t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hs1 := hint_single q t₁ ht₁ h1
    have hs2 := hint_single q t₂ ht₂ h2
    exact hne (Finset.singleton_injective (hs1.symm.trans hs2))
  have hint_card : intSet.card = ∑ t ∈ interiorRounds K, (roundSupp Z t).card := by
    refine Finset.card_biUnion fun t₁ ht₁ t₂ ht₂ hne => hdisj_int_int t₁ ht₁ t₂ ht₂ hne
  have hdisj_union_int : Disjoint (A ∪ B) intSet := by
    rw [Finset.disjoint_left]
    intro q hqAB hqint
    rcases Finset.mem_biUnion.mp hqint with ⟨t, ht, hqt⟩
    exact Finset.disjoint_left.mp (hdisj_AB_int t ht) hqAB hqt
  have hsum_le : (A ∪ B).card + ∑ t ∈ interiorRounds K, (roundSupp Z t).card ≤ n := by
    rw [← hint_card, ← Finset.card_union_of_disjoint hdisj_union_int]
    calc ((A ∪ B) ∪ intSet).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_univ _
      _ = n := by simp
  refine ⟨hdisj_AB_int, hdisj_int_int, hsum_le, ?_⟩
  -- Partition `Finset.univ : Finset (Fin n)` into 4 pairwise disjoint pieces:
  -- `symmDiff A B`, `A ∩ B`, `intSet`, and `rest := univ \ ((A ∪ B) ∪ intSet)`.
  set rest := (Finset.univ : Finset (Fin n)) \ ((A ∪ B) ∪ intSet)
  have hdisj_sd_cap : Disjoint (symmDiff A B) (A ∩ B) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rw [Finset.mem_symmDiff] at h1; rw [Finset.mem_inter] at h2; tauto
  have hunion_AB : (symmDiff A B) ∪ (A ∩ B) = A ∪ B := by
    ext q; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
  have hrest_card : rest.card = n - ((A ∪ B).card + ∑ t ∈ interiorRounds K, (roundSupp Z t).card) := by
    dsimp only [rest]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj_union_int, hint_card]
  have huniv : (Finset.univ : Finset (Fin n)) = ((symmDiff A B ∪ (A ∩ B)) ∪ intSet) ∪ rest := by
    rw [hunion_AB]
    exact (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  unfold multiWordProb
  rw [huniv, Finset.prod_union (by rw [hunion_AB]; exact Finset.disjoint_sdiff),
    Finset.prod_union (by rw [hunion_AB]; exact hdisj_union_int),
    Finset.prod_union hdisj_sd_cap]
  -- Evaluate `wordProb` on each of the 4 pieces!
  have hsd : ∏ q ∈ symmDiff A B, wordProb p (cssDeadTimeRet K v) (Z q) =
      (p * (1 - v)) ^ (symmDiff A B).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v)]
    dsimp only
    have hqAB : q ∈ A ∪ B := hunion_AB ▸ Finset.mem_union_left _ hq
    have hqnot_int : ∀ t ∈ interiorRounds K, q ∉ roundSupp Z t :=
      fun t ht => Finset.disjoint_left.mp (hdisj_AB_int t ht) hqAB
    rcases Finset.mem_symmDiff.mp hq with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · have hsupp : wordSupport (Z q) = {0} := by
        ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases ht0 : t = 0
        · subst ht0; simpa [A, roundSupp] using hA
        · by_cases htL : t = Fin.last K
          · subst htL; simp only [ht0, iff_false]
            intro h; exact hB (by simpa [B, roundSupp] using h)
          · simp only [ht0, iff_false]
            intro h; exact hqnot_int t (by simp [interiorRounds, ht0, htL]) (by simpa [roundSupp] using h)
      rw [hsupp, if_neg (Finset.singleton_ne_empty _), if_pos (Or.inl rfl)]
    · have hsupp : wordSupport (Z q) = {Fin.last K} := by
        ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases htL : t = Fin.last K
        · subst htL; simpa [B, roundSupp] using hB
        · by_cases ht0 : t = 0
          · subst ht0; simp only [htL, iff_false]
            intro h; exact hA (by simpa [A, roundSupp] using h)
          · simp only [htL, iff_false]
            intro h; exact hqnot_int t (by simp [interiorRounds, ht0, htL]) (by simpa [roundSupp] using h)
      rw [hsupp, if_neg (Finset.singleton_ne_empty _), if_pos (Or.inr rfl)]
  have hcap : ∏ q ∈ A ∩ B, wordProb p (cssDeadTimeRet K v) (Z q) = (p * v) ^ (A ∩ B).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v)]
    dsimp only
    rcases Finset.mem_inter.mp hq with ⟨hA, hB⟩
    have hqAB : q ∈ A ∪ B := Finset.mem_union_left _ hA
    have hqnot_int : ∀ t ∈ interiorRounds K, q ∉ roundSupp Z t :=
      fun t ht => Finset.disjoint_left.mp (hdisj_AB_int t ht) hqAB
    have hsupp : wordSupport (Z q) = {0, Fin.last K} := by
      ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases ht0 : t = 0
      · subst ht0; simp [show Z q 0 = true from by simpa [A, roundSupp] using hA]
      · by_cases htL : t = Fin.last K
        · subst htL; simp [show Z q (Fin.last K) = true from by simpa [B, roundSupp] using hB]
        · simp only [ht0, htL, or_self, iff_false]
          intro h; exact hqnot_int t (by simp [interiorRounds, ht0, htL]) (by simpa [roundSupp] using h)
    have hne0 : ({0, Fin.last K} : Finset (Fin (K + 1))) ≠ ∅ := Finset.insert_ne_empty _ _
    have hc2 : ({0, Fin.last K} : Finset (Fin (K + 1))).card = 2 := Finset.card_pair h0ne
    have hnot_bd1 : ¬(({0, Fin.last K} : Finset (Fin (K + 1))) = {0} ∨
        ({0, Fin.last K} : Finset (Fin (K + 1))) = {Fin.last K}) := by
      rintro (h | h) <;> (have := congrArg Finset.card h; simp [hc2] at this)
    rw [hsupp, if_neg hne0, if_neg hnot_bd1, if_neg (by omega), if_pos rfl]
  have hint_prod : ∏ q ∈ intSet, wordProb p (cssDeadTimeRet K v) (Z q) =
      p ^ (∑ t ∈ interiorRounds K, (roundSupp Z t).card) := by
    rw [← hint_card, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun q hq => ?_
    rcases Finset.mem_biUnion.mp hq with ⟨t, ht, hqt⟩
    have hs := hint_single q t ht hqt
    have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
    have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
    rw [wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v)]
    dsimp only
    have hnot_bd1 : ¬(({t} : Finset (Fin (K + 1))) = {0} ∨ ({t} : Finset (Fin (K + 1))) = {Fin.last K}) := by
      rintro (h | h)
      · exact ht0 (Finset.singleton_injective h)
      · exact htL (Finset.singleton_injective h)
    rw [hs, if_neg (Finset.singleton_ne_empty _), if_neg hnot_bd1, if_pos (Finset.card_singleton t)]
  have hrest_prod : ∏ q ∈ rest, wordProb p (cssDeadTimeRet K v) (Z q) =
      (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - ((A ∪ B).card + ∑ t ∈ interiorRounds K, (roundSupp Z t).card)) := by
    rw [← hrest_card, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hnot : q ∉ (A ∪ B) ∪ intSet := (Finset.mem_sdiff.mp hq).2
    have hsupp : wordSupport (Z q) = ∅ := by
      ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hzt
      apply hnot
      by_cases ht0 : t = 0
      · subst ht0; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa [A, roundSupp] using hzt))
      · by_cases htL : t = Fin.last K
        · subst htL; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa [B, roundSupp] using hzt))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, by simp [interiorRounds, ht0, htL],
            by simpa [roundSupp] using hzt⟩)
    rw [wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v)]
    dsimp only
    rw [if_pos hsupp]
  rw [hsd, hcap, hint_prod, hrest_prod]
  have hAB : (A ∪ B).card = (symmDiff A B).card + (A ∩ B).card := card_union_eq_symmDiff_add_inter A B
  rw [hAB, pow_add, pow_add, mul_pow, mul_pow]
  ring

/-! ### 4. Stages 1–3 of Theorem 2: exponent bounds and two-class reduction -/

section StructuralStages

variable {n r : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

/-- Total active fault-support weight `|A ∪ B| + ∑_{0 < t < K} |I_t|` of a `(K + 1)`-round
trajectory. -/
def trajWeight {K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) : ℕ :=
  (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card +
    ∑ t ∈ interiorRounds K, (roundSupp Z t).card

lemma witness_compatible_decomp {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} (hrec : cssSyndromeRecord C Z = witnessRecord P K) :
    let c₁ := symmDiff (roundSupp Z 0) P.S₁
    let cLast := symmDiff (roundSupp Z (Fin.last K)) P.S₂
    let cInt := totalSymmDiff (interiorRounds K) (roundSupp Z)
    C.inKer c₁ ∧ C.inKer cLast ∧
    (∀ t ∈ interiorRounds K, C.inKer (roundSupp Z t)) ∧
    C.inKer cInt ∧
    symmDiff (terminalErr Z) (P.S₁ ∪ P.S₂) = symmDiff (symmDiff c₁ cLast) cInt ∧
    C.inKer (symmDiff (terminalErr Z) (P.S₁ ∪ P.S₂)) := by
  dsimp only
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hc1 : C.inKer (symmDiff (roundSupp Z 0) P.S₁) := by
    rw [← C.syndrome_eq_iff_symmDiff_inKer]
    have := congrFun hrec 0
    simpa [cssSyndromeRecord, witnessRecord] using this
  have hcL : C.inKer (symmDiff (roundSupp Z (Fin.last K)) P.S₂) := by
    rw [← C.syndrome_eq_iff_symmDiff_inKer]
    have := congrFun hrec (Fin.last K)
    simpa [cssSyndromeRecord, witnessRecord, h0ne.symm] using this
  have hint : ∀ t ∈ interiorRounds K, C.inKer (roundSupp Z t) := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
    have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
    rw [C.inKer_iff_syndrome_zero]
    have := congrFun hrec t
    simpa [cssSyndromeRecord, witnessRecord, ht0, htL] using this
  have hcInt : C.inKer (totalSymmDiff (interiorRounds K) (roundSupp Z)) :=
    C.totalSymmDiff_inKer _ _ hint
  have hterm : terminalErr Z =
      symmDiff (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K)))
        (totalSymmDiff (interiorRounds K) (roundSupp Z)) := by
    unfold terminalErr
    have huniv : (Finset.univ : Finset (Fin (K + 1))) =
        insert 0 (insert (Fin.last K) (interiorRounds K)) := by
      ext t; simp [interiorRounds]; tauto
    have h0not : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by
      simp [interiorRounds, h0ne]
    have hLnot : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
    rw [huniv, totalSymmDiff_insert h0not, totalSymmDiff_insert hLnot, symmDiff_assoc]
  have hS12 : symmDiff P.S₁ P.S₂ = P.S₁ ∪ P.S₂ := symmDiff_eq_union_of_disjoint P.disj_12
  have hdiff : symmDiff (terminalErr Z) (P.S₁ ∪ P.S₂) =
      symmDiff (symmDiff (symmDiff (roundSupp Z 0) P.S₁)
        (symmDiff (roundSupp Z (Fin.last K)) P.S₂))
        (totalSymmDiff (interiorRounds K) (roundSupp Z)) := by
    rw [hterm, ← hS12]
    -- Pure abelian-group identity in `(Finset (Fin n), symmDiff)`:
    -- `(A ∆ B ∆ I) ∆ (S₁ ∆ S₂) = ((A ∆ S₁) ∆ (B ∆ S₂)) ∆ I`.
    set A := roundSupp Z 0
    set B := roundSupp Z (Fin.last K)
    set I := totalSymmDiff (interiorRounds K) (roundSupp Z)
    calc symmDiff (symmDiff (symmDiff A B) I) (symmDiff P.S₁ P.S₂)
        = symmDiff (symmDiff (symmDiff A B) (symmDiff P.S₁ P.S₂)) I := by
            rw [symmDiff_assoc, symmDiff_comm I, ← symmDiff_assoc]
      _ = symmDiff (symmDiff (symmDiff A P.S₁) (symmDiff B P.S₂)) I := by
            congr 1
            calc symmDiff (symmDiff A B) (symmDiff P.S₁ P.S₂)
                = symmDiff A (symmDiff B (symmDiff P.S₁ P.S₂)) := symmDiff_assoc _ _ _
              _ = symmDiff A (symmDiff P.S₁ (symmDiff B P.S₂)) := by
                    rw [← symmDiff_assoc B, symmDiff_comm B P.S₁, symmDiff_assoc]
              _ = symmDiff (symmDiff A P.S₁) (symmDiff B P.S₂) := (symmDiff_assoc _ _ _).symm
  have hker_tot : C.inKer (symmDiff (terminalErr Z) (P.S₁ ∪ P.S₂)) := by
    rw [hdiff]
    exact C.inKer_symmDiff (C.inKer_symmDiff hc1 hcL) hcInt
  exact ⟨hc1, hcL, hint, hcInt, hdiff, hker_tot⟩

/-- Helper: boundary supports `(A, B)` of any compatible trajectory satisfy `|B| ≥ 1`, `|A| ≥ 1`,
and distance lower bounds on `|A ∆ B|`. -/
lemma boundary_card_bounds {A B : Finset (Fin n)}
    (hA : C.syndrome A = C.syndrome P.S₁) (hB : C.syndrome B = C.syndrome P.S₂) :
    let c₁ := symmDiff A P.S₁
    let c₂ := symmDiff B P.S₂
    1 ≤ B.card ∧ 1 ≤ A.card ∧
    (symmDiff c₁ c₂ ∈ C.stabX → C.halfDist + 1 ≤ (symmDiff A B).card) ∧
    (symmDiff c₁ c₂ ∉ C.stabX → C.halfDist ≤ (symmDiff A B).card) := by
  dsimp only
  set c₁ := symmDiff A P.S₁
  set c₂ := symmDiff B P.S₂
  have hc1 : C.inKer c₁ := (C.syndrome_eq_iff_symmDiff_inKer A P.S₁).mp hA
  have hc2 : C.inKer c₂ := (C.syndrome_eq_iff_symmDiff_inKer B P.S₂).mp hB
  have hc12 : C.inKer (symmDiff c₁ c₂) := C.inKer_symmDiff hc1 hc2
  have hS12 : symmDiff P.S₁ P.S₂ = P.S₁ ∪ P.S₂ := symmDiff_eq_union_of_disjoint P.disj_12
  have hS12_card : (P.S₁ ∪ P.S₂).card = C.halfDist + 1 := by
    rw [Finset.card_union_of_disjoint P.disj_12, P.card_S₁, P.card_S₂]
  have hAB_eq : symmDiff (symmDiff A B) (P.S₁ ∪ P.S₂) = symmDiff c₁ c₂ := by
    rw [← hS12]
    calc symmDiff (symmDiff A B) (symmDiff P.S₁ P.S₂)
        = symmDiff A (symmDiff B (symmDiff P.S₁ P.S₂)) := symmDiff_assoc _ _ _
      _ = symmDiff A (symmDiff P.S₁ (symmDiff B P.S₂)) := by
            rw [← symmDiff_assoc B, symmDiff_comm B P.S₁, symmDiff_assoc]
      _ = symmDiff c₁ c₂ := (symmDiff_assoc _ _ _).symm
  have hB1 : 1 ≤ B.card := by
    by_contra h0
    have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hkerS2 : C.inKer P.S₂ := by
      have : c₂ = P.S₂ := by dsimp only [c₂]; rw [hBe, symmDiff_empty_left]
      rwa [← this]
    exact C.no_weight_one_ker hkerS2 P.card_S₂
  have hA1 : 1 ≤ A.card := by
    by_contra h0
    have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hkerS1 : C.inKer P.S₁ := by
      have : c₁ = P.S₁ := by dsimp only [c₁]; rw [hAe, symmDiff_empty_left]
      rwa [← this]
    -- If `S₁ ∈ ker H_Z`, then `Lbar ∆ S₁ = S₂ ∪ R` has weight `m + 1 < 2m + 1`!
    -- Wait: if `S₁ ∈ S_X`, `Lbar ∆ S₁` is a logical of weight `m+1 < 2m+1`;
    -- if `S₁ ∉ S_X`, `S₁` itself is a logical of weight `m < 2m+1`!
    by_cases hS1stab : P.S₁ ∈ C.stabX
    · have hker' : C.inKer (symmDiff C.minLogical P.S₁) := C.inKer_symmDiff C.minLogical_inKer hkerS1
      have hnotstab' : symmDiff C.minLogical P.S₁ ∉ C.stabX := by
        intro hmem
        apply C.minLogical_not_mem_stabX
        have heq : C.minLogical = symmDiff (symmDiff C.minLogical P.S₁) P.S₁ :=
          (symmDiff_symmDiff_cancel_right P.S₁ C.minLogical).symm
        rw [heq]
        exact C.symmDiff_mem_stabX _ hmem _ hS1stab
      have hdisj : Disjoint P.S₁ (P.S₂ ∪ P.R) := Finset.disjoint_union_right.mpr ⟨P.disj_12, P.disj_1R⟩
      have hsub : symmDiff C.minLogical P.S₁ = P.S₂ ∪ P.R := by
        rw [← P.union_eq, Finset.union_assoc, ← symmDiff_eq_union_of_disjoint hdisj,
          symmDiff_comm P.S₁, symmDiff_symmDiff_cancel_right]
      have hcard := C.dist_le _ hker' hnotstab'
      rw [hsub, Finset.card_union_of_disjoint P.disj_2R, P.card_S₂, P.card_R] at hcard
      have hm := C.halfDist_pos
      omega
    · have hcard := C.dist_le P.S₁ hkerS1 hS1stab
      rw [P.card_S₁] at hcard
      omega
  refine ⟨hB1, hA1, ?_, ?_⟩
  · -- Reference class: `c₁ ∆ c₂ ∈ S_X`, so `Lbar ∆ (c₁ ∆ c₂)` has weight `≥ 2m + 1`,
    -- and `A ∆ B = R ∆ (Lbar ∆ (c₁ ∆ c₂))`.
    intro hstab
    have hdisjR : Disjoint (P.S₁ ∪ P.S₂) P.R :=
      Finset.disjoint_union_left.mpr ⟨P.disj_1R, P.disj_2R⟩
    have hLbar : symmDiff (P.S₁ ∪ P.S₂) P.R = C.minLogical := by
      rw [symmDiff_eq_union_of_disjoint hdisjR, P.union_eq]
    have hLshift_ker : C.inKer (symmDiff C.minLogical (symmDiff c₁ c₂)) :=
      C.inKer_symmDiff C.minLogical_inKer hc12
    have hLshift_not : symmDiff C.minLogical (symmDiff c₁ c₂) ∉ C.stabX := by
      intro hmem
      apply C.minLogical_not_mem_stabX
      have heq : C.minLogical = symmDiff (symmDiff C.minLogical (symmDiff c₁ c₂)) (symmDiff c₁ c₂) :=
        (symmDiff_symmDiff_cancel_right _ _).symm
      rw [heq]
      exact C.symmDiff_mem_stabX _ hmem _ hstab
    have hdist := C.dist_le _ hLshift_ker hLshift_not
    have hrel : symmDiff (symmDiff A B) P.R = symmDiff C.minLogical (symmDiff c₁ c₂) := by
      have h1 : symmDiff A B = symmDiff (P.S₁ ∪ P.S₂) (symmDiff c₁ c₂) := by
        calc symmDiff A B
            = symmDiff (symmDiff (symmDiff A B) (P.S₁ ∪ P.S₂)) (P.S₁ ∪ P.S₂) :=
                (symmDiff_symmDiff_cancel_right (P.S₁ ∪ P.S₂) (symmDiff A B)).symm
          _ = symmDiff (symmDiff c₁ c₂) (P.S₁ ∪ P.S₂) := by rw [hAB_eq]
          _ = symmDiff (P.S₁ ∪ P.S₂) (symmDiff c₁ c₂) := symmDiff_comm _ _
      calc symmDiff (symmDiff A B) P.R
          = symmDiff (symmDiff (P.S₁ ∪ P.S₂) (symmDiff c₁ c₂)) P.R := by rw [h1]
        _ = symmDiff (symmDiff (symmDiff c₁ c₂) (P.S₁ ∪ P.S₂)) P.R := by rw [symmDiff_comm (P.S₁ ∪ P.S₂)]
        _ = symmDiff (symmDiff c₁ c₂) (symmDiff (P.S₁ ∪ P.S₂) P.R) := symmDiff_assoc _ _ _
        _ = symmDiff (symmDiff c₁ c₂) C.minLogical := by rw [hLbar]
        _ = symmDiff C.minLogical (symmDiff c₁ c₂) := symmDiff_comm _ _
    have htri := card_symmDiff_le_add (symmDiff A B) P.R
    rw [hrel, P.card_R] at htri
    omega
  · -- Nontrivial class: `c₁ ∆ c₂ ∉ S_X` has weight `≥ 2m + 1`, and `c₁ ∆ c₂ = (A ∆ B) ∆ (S₁ ∪ S₂)`.
    intro hnot
    have hdist := C.dist_le _ hc12 hnot
    have htri := card_symmDiff_le_add (symmDiff A B) (P.S₁ ∪ P.S₂)
    rw [hAB_eq, hS12_card] at htri
    omega

/-- **Stage 1 of Theorem 2**: Every compatible trajectory on `witnessRecord P K` has
`trajWeight Z ≥ m + 1`, and any compatible trajectory with a nonempty interior fault has
`trajWeight Z ≥ m + 2`. -/
theorem css_stage1_interior_subleading {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} (hrec : cssSyndromeRecord C Z = witnessRecord P K) :
    C.halfDist + 1 ≤ trajWeight Z ∧
    ((∃ t ∈ interiorRounds K, roundSupp Z t ≠ ∅) → C.halfDist + 2 ≤ trajWeight Z) := by
  have hdec := witness_compatible_decomp C P hK hrec
  rcases hdec with ⟨hc1, hcL, hint, hcInt, _, _⟩
  have hA_syn : C.syndrome (roundSupp Z 0) = C.syndrome P.S₁ :=
    (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hc1
  have hB_syn : C.syndrome (roundSupp Z (Fin.last K)) = C.syndrome P.S₂ :=
    (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hcL
  have hbd := boundary_card_bounds C P hA_syn hB_syn
  rcases hbd with ⟨hB1, _, h0_lb, h1_lb⟩
  have hAB_ge_sd : (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card ≤
      (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card := by
    have := card_union_eq_symmDiff_add_inter (roundSupp Z 0) (roundSupp Z (Fin.last K)); omega
  -- Helper: if `∃ t ∈ interiorRounds K, I_t ≠ ∅`, then `∑ |I_t| ≥ 2` (or `≥ 2m + 1` if logical).
  have hint_ge2 : (∃ t ∈ interiorRounds K, roundSupp Z t ≠ ∅) →
      2 ≤ ∑ t ∈ interiorRounds K, (roundSupp Z t).card := by
    rintro ⟨t, ht, hne⟩
    have hpos : 1 ≤ (roundSupp Z t).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hne1 : (roundSupp Z t).card ≠ 1 := C.no_weight_one_ker (hint t ht)
    have hle : (roundSupp Z t).card ≤ ∑ s ∈ interiorRounds K, (roundSupp Z s).card :=
      Finset.single_le_sum (f := fun s => (roundSupp Z s).card) (fun _ _ => Nat.zero_le _) ht
    omega
  constructor
  · -- Show `m + 1 ≤ trajWeight Z` unconditionally!
    unfold trajWeight
    by_cases hstab : symmDiff (symmDiff (roundSupp Z 0) P.S₁)
        (symmDiff (roundSupp Z (Fin.last K)) P.S₂) ∈ C.stabX
    · have h := h0_lb hstab; omega
    · -- Either interior is nonempty (so `∑ |I_t| ≥ 2` and `|A ∪ B| ≥ m`, total `≥ m + 2`),
      -- or interior is empty and we check `|A ∪ B| ≥ m + 1`!
      have hsd := h1_lb hstab
      -- Even better: for ANY nontrivial `(c₁, c₂)`, `|A ∪ B| ≥ m + 1`!
      -- Proof: `|A ∪ B| = |A ∆ B| + |A ∩ B|`. If `|A ∩ B| ≥ 1`, `≥ m + 1`.
      -- If `A ∩ B = ∅`, then `|A ∪ B| = |A| + |B|`, and one of `c₁, c₂` is not in `stabX`!
      by_cases hcap : 1 ≤ (roundSupp Z 0 ∩ roundSupp Z (Fin.last K)).card
      · have := card_union_eq_symmDiff_add_inter (roundSupp Z 0) (roundSupp Z (Fin.last K)); omega
      · -- `A ∩ B = ∅`: show `m + 1 ≤ (A ∪ B).card`.
        by_cases hc1s : symmDiff (roundSupp Z 0) P.S₁ ∈ C.stabX
        · have hc2ns : symmDiff (roundSupp Z (Fin.last K)) P.S₂ ∉ C.stabX :=
            fun hc2s => hstab (C.symmDiff_mem_stabX _ hc1s _ hc2s)
          have hdist := C.dist_le _ hcL hc2ns
          have htri := card_symmDiff_le_add (roundSupp Z (Fin.last K)) P.S₂
          rw [P.card_S₂] at htri
          have hB_le : (roundSupp Z (Fin.last K)).card ≤ (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card :=
            Finset.card_le_card Finset.subset_union_right
          have hm := C.halfDist_pos
          omega
        · have hdist := C.dist_le _ hc1 hc1s
          have htri := card_symmDiff_le_add (roundSupp Z 0) P.S₁
          rw [P.card_S₁] at htri
          have hA_le : (roundSupp Z 0).card ≤ (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card :=
            Finset.card_le_card Finset.subset_union_left
          omega
  · -- Show `m + 2 ≤ trajWeight Z` when some interior fault is nonempty.
    intro hex
    unfold trajWeight
    have h2 := hint_ge2 hex
    by_cases hstab : symmDiff (symmDiff (roundSupp Z 0) P.S₁)
        (symmDiff (roundSupp Z (Fin.last K)) P.S₂) ∈ C.stabX
    · have h := h0_lb hstab; omega
    · have h := h1_lb hstab; omega

/-- **Stages 2 & 3 of Theorem 2**: Exact structural classification of ALL minimum-weight
(`trajWeight Z = m + 1`) compatible trajectories on `witnessRecord P K`:
* Every such trajectory has NO interior faults (`roundSupp Z t = ∅` for all interior `t`).
* If its logical class is `0`: `|A ∪ B| = m + 1`, `|A ∆ B| = m + 1`, `|A ∩ B| = 0`.
* If its logical class is `≠ 0`: `|A ∪ B| = m + 1`, `|A ∆ B| = m`, `|A ∩ B| = 1`, AND its logical
  class MUST equal `C.barLClass`! -/
theorem css_stage2_stage3_classification {K : ℕ} (hK : 2 ≤ K)
    {Z : Fin n → Fin (K + 1) → Bool} (hrec : cssSyndromeRecord C Z = witnessRecord P K)
    (hmin : trajWeight Z = C.halfDist + 1) :
    let A := roundSupp Z 0
    let B := roundSupp Z (Fin.last K)
    (∀ t ∈ interiorRounds K, roundSupp Z t = ∅) ∧
    (cssTrajClass C (P.S₁ ∪ P.S₂) Z = some C.zeroClass →
      (A ∪ B).card = C.halfDist + 1 ∧ (symmDiff A B).card = C.halfDist + 1 ∧ (A ∩ B).card = 0) ∧
    (∀ ℓ, cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ → ℓ ≠ C.zeroClass →
      ℓ = C.barLClass ∧ (A ∪ B).card = C.halfDist + 1 ∧
      (symmDiff A B).card = C.halfDist ∧ (A ∩ B).card = 1) := by
  dsimp only
  set A := roundSupp Z 0
  set B := roundSupp Z (Fin.last K)
  have hdec := witness_compatible_decomp C P hK hrec
  rcases hdec with ⟨hc1, hcL, _, _, hdiff, hker_tot⟩
  have hst1 := css_stage1_interior_subleading C P hK hrec
  have hno_int : ∀ t ∈ interiorRounds K, roundSupp Z t = ∅ := by
    intro t ht
    by_contra hne
    have := hst1.2 ⟨t, ht, hne⟩
    omega
  have hint_sum : ∑ t ∈ interiorRounds K, (roundSupp Z t).card = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hno_int t ht, Finset.card_empty]
  have hcInt_empty : totalSymmDiff (interiorRounds K) (roundSupp Z) = ∅ := by
    ext q; simp only [totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    have hfilt : (interiorRounds K).filter (fun t => q ∈ roundSupp Z t) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro ht; rw [hno_int t ht]; exact Finset.notMem_empty q
    rw [hfilt]; simp
  have hAB_card : (A ∪ B).card = C.halfDist + 1 := by
    unfold trajWeight at hmin; rw [hint_sum] at hmin; omega
  have hcls_eq : cssTrajClass C (P.S₁ ∪ P.S₂) Z = some (C.classOf _ hker_tot) := by
    unfold cssTrajClass; rw [dif_pos hker_tot]
  have hdiff_bd : symmDiff (terminalErr Z) (P.S₁ ∪ P.S₂) =
      symmDiff (symmDiff A P.S₁) (symmDiff B P.S₂) := by
    rw [hdiff, hcInt_empty, symmDiff_empty_right]
  have hA_syn : C.syndrome A = C.syndrome P.S₁ := (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hc1
  have hB_syn : C.syndrome B = C.syndrome P.S₂ := (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hcL
  rcases boundary_card_bounds C P hA_syn hB_syn with ⟨hB1, hA1, h0_lb, h1_lb⟩
  have hpart := card_union_eq_symmDiff_add_inter A B
  refine ⟨hno_int, ?_, ?_⟩
  · -- Stage 2: Reference class `0`.
    intro h0
    rw [hcls_eq, Option.some.injEq, C.classOf_eq_zeroClass_iff, hdiff_bd] at h0
    have hsd_lb := h0_lb h0
    omega
  · -- Stage 3: Nontrivial class `ℓ ≠ 0`.
    intro ℓ hℓ hℓ0
    rw [hcls_eq, Option.some.injEq] at hℓ
    subst hℓ
    have hnot_stab : symmDiff (symmDiff A P.S₁) (symmDiff B P.S₂) ∉ C.stabX := by
      intro hmem; apply hℓ0
      rw [C.classOf_eq_zeroClass_iff, hdiff_bd]; exact hmem
    have hsd_lb := h1_lb hnot_stab
    set c₁ := symmDiff A P.S₁
    set c₂ := symmDiff B P.S₂
    have h2u := two_mul_card_union_eq A B
    have hm := C.halfDist_pos
    -- Prove `|A ∆ B| = m` and `|A ∩ B| = 1` by case split on whether `c₁, c₂ ∈ S_X`.
    have hsd_eq : (symmDiff A B).card = C.halfDist := by
      by_cases hc1s : c₁ ∈ C.stabX
      · -- `c₁ ∈ S_X`, so `c₂ ∉ S_X` has weight `≥ 2m + 1`, hence `|B| ≥ 2m`, forcing `m = 1, |B| = 2, |A| = 1`.
        have hc2ns : c₂ ∉ C.stabX := fun hc2s => hnot_stab (C.symmDiff_mem_stabX _ hc1s _ hc2s)
        have hdist2 : 2 * C.halfDist + 1 ≤ (symmDiff B P.S₂).card := C.dist_le c₂ hcL hc2ns
        have htri2 := card_symmDiff_le_add B P.S₂
        rw [P.card_S₂] at htri2
        have hB_ge : 2 * C.halfDist ≤ B.card := by omega
        omega
      · by_cases hc2s : c₂ ∈ C.stabX
        · -- `c₁ ∉ S_X, c₂ ∈ S_X`: `|A| ≥ m + 1`, `|B| ≥ 1`, and `2(m+1) = |A| + |B| + |A ∆ B|`.
          have hdist1 : 2 * C.halfDist + 1 ≤ (symmDiff A P.S₁).card := C.dist_le c₁ hc1 hc1s
          have htri1 := card_symmDiff_le_add A P.S₁
          rw [P.card_S₁] at htri1
          have hA_ge : C.halfDist + 1 ≤ A.card := by omega
          omega
        · -- Both `c₁, c₂ ∉ S_X`: `|A| ≥ m + 1`, `|B| ≥ 2m`, contradicting `2(m+1) = |A| + |B| + |A ∆ B|`.
          have hdist1 : 2 * C.halfDist + 1 ≤ (symmDiff A P.S₁).card := C.dist_le c₁ hc1 hc1s
          have htri1 := card_symmDiff_le_add A P.S₁
          rw [P.card_S₁] at htri1
          have hdist2 : 2 * C.halfDist + 1 ≤ (symmDiff B P.S₂).card := C.dist_le c₂ hcL hc2s
          have htri2 := card_symmDiff_le_add B P.S₂
          rw [P.card_S₂] at htri2
          omega
    have hcap_eq : (A ∩ B).card = 1 := by omega
    -- Now prove `c_tot ∆ Lbar ∈ S_X`, i.e., `classOf c_tot = C.barLClass`!
    have hcls_barL : C.classOf _ hker_tot = C.barLClass := by
      rw [CSSCode.barLClass, C.classOf_eq_iff]
      apply C.mem_stabX_of_inKer_of_card_lt (C.inKer_symmDiff hker_tot C.minLogical_inKer)
      -- Show `c_tot = symmDiff (P.S₁ ∪ P.S₂) (symmDiff A B)` and `Lbar = symmDiff (P.S₁ ∪ P.S₂) R`,
      -- so `c_tot ∆ Lbar = symmDiff (symmDiff A B) R`, which has weight `≤ m + m = 2m < 2m + 1`!
      have hS12 : symmDiff P.S₁ P.S₂ = P.S₁ ∪ P.S₂ := symmDiff_eq_union_of_disjoint P.disj_12
      have hctot_eq : symmDiff (terminalErr Z) (P.S₁ ∪ P.S₂) =
          symmDiff (P.S₁ ∪ P.S₂) (symmDiff A B) := by
        rw [hdiff_bd, ← hS12]
        calc symmDiff (symmDiff A P.S₁) (symmDiff B P.S₂)
            = symmDiff (symmDiff A B) (symmDiff P.S₁ P.S₂) := by
                calc symmDiff (symmDiff A P.S₁) (symmDiff B P.S₂)
                    = symmDiff A (symmDiff P.S₁ (symmDiff B P.S₂)) := symmDiff_assoc _ _ _
                  _ = symmDiff A (symmDiff B (symmDiff P.S₁ P.S₂)) := by
                        rw [← symmDiff_assoc P.S₁, symmDiff_comm P.S₁ B, symmDiff_assoc]
                  _ = symmDiff (symmDiff A B) (symmDiff P.S₁ P.S₂) := (symmDiff_assoc _ _ _).symm
          _ = symmDiff (symmDiff P.S₁ P.S₂) (symmDiff A B) := symmDiff_comm _ _
      have hdisjR : Disjoint (P.S₁ ∪ P.S₂) P.R :=
        Finset.disjoint_union_left.mpr ⟨P.disj_1R, P.disj_2R⟩
      have hLbar : C.minLogical = symmDiff (P.S₁ ∪ P.S₂) P.R := by
        rw [symmDiff_eq_union_of_disjoint hdisjR, P.union_eq]
      have hcancel : symmDiff (symmDiff (terminalErr Z) (P.S₁ ∪ P.S₂)) C.minLogical =
          symmDiff (symmDiff A B) P.R := by
        rw [hctot_eq, hLbar, symmDiff_comm (P.S₁ ∪ P.S₂) (symmDiff A B), symmDiff_assoc,
          symmDiff_symmDiff_cancel_left]
      rw [hcancel]
      have htri := card_symmDiff_le_add (symmDiff A B) P.R
      rw [hsd_eq, P.card_R] at htri
      omega
    exact ⟨hcls_barL, hAB_card, hsd_eq, hcap_eq⟩

/-! ### 5. Exact multiplicities `N_ℓ` and uniform polynomial expansions -/

/-- Set of compatible minimum-union (`|A ∪ B| = m + 1`) boundary-only trajectories on
`witnessRecord P K` in logical class `ℓ`. Note that boundary-only trajectories are in canonical
bijection with compatible boundary pairs `(A, B)` with `|A ∪ B| = m + 1`, so `N_ℓ` is independent
of `K`! -/
def leadBoundaryPairs (ℓ : C.LogicalClass) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter fun AB =>
    C.syndrome AB.1 = C.syndrome P.S₁ ∧
    C.syndrome AB.2 = C.syndrome P.S₂ ∧
    (AB.1 ∪ AB.2).card = C.halfDist + 1 ∧
    ∃ h : C.inKer (symmDiff (symmDiff AB.1 AB.2) (P.S₁ ∪ P.S₂)),
      C.classOf _ h = ℓ

/-- Leading multiplicity `N_ℓ` of minimum-union boundary pairs in class `ℓ`. -/
def cssMult (ℓ : C.LogicalClass) : ℕ := (leadBoundaryPairs C P ℓ).card

/-- `N₀ ≥ 1` (witnessed by `(A, B) = (S₁, S₂)`). -/
theorem cssMult_zero_pos : 1 ≤ cssMult C P C.zeroClass := by
  unfold cssMult
  refine Finset.card_pos.mpr ⟨(P.S₁, P.S₂), ?_⟩
  rw [leadBoundaryPairs, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, rfl, rfl, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint P.disj_12, P.card_S₁, P.card_S₂]
  · have heq : symmDiff (symmDiff P.S₁ P.S₂) (P.S₁ ∪ P.S₂) = ∅ := by
      rw [symmDiff_eq_union_of_disjoint P.disj_12, symmDiff_self_empty]
    refine ⟨by rw [heq]; exact C.inKer_empty, ?_⟩
    rw [C.classOf_eq_zeroClass_iff, heq]
    exact C.empty_mem_stabX

/-- `N_{ℓ(Lbar)} ≥ 1` (witnessed by `(A, B) = (R ∪ S₂, S₂)`, corresponding to `(c₁, c_{K+1}) = (Lbar, 0)`). -/
theorem cssMult_barL_pos : 1 ≤ cssMult C P C.barLClass := by
  unfold cssMult
  refine Finset.card_pos.mpr ⟨(P.R ∪ P.S₂, P.S₂), ?_⟩
  rw [leadBoundaryPairs, Finset.mem_filter]
  have hdisj1 : Disjoint P.S₁ (P.R ∪ P.S₂) :=
    Finset.disjoint_union_right.mpr ⟨P.disj_1R, P.disj_12⟩
  have hLbar_eq : symmDiff (P.R ∪ P.S₂) P.S₁ = C.minLogical := by
    rw [symmDiff_eq_union_of_disjoint hdisj1.symm, ← P.union_eq]
    ext q; simp only [Finset.mem_union]; tauto
  have hsyn1 : C.syndrome (P.R ∪ P.S₂) = C.syndrome P.S₁ := by
    rw [C.syndrome_eq_iff_symmDiff_inKer, hLbar_eq]
    exact C.minLogical_inKer
  have hunion : (P.R ∪ P.S₂) ∪ P.S₂ = P.R ∪ P.S₂ := by ext q; simp
  have hcard : ((P.R ∪ P.S₂) ∪ P.S₂).card = C.halfDist + 1 := by
    rw [hunion, Finset.card_union_of_disjoint P.disj_2R.symm, P.card_R, P.card_S₂]
  have hdiff : symmDiff (symmDiff (P.R ∪ P.S₂) P.S₂) (P.S₁ ∪ P.S₂) = C.minLogical := by
    have h1 : symmDiff (P.R ∪ P.S₂) P.S₂ = P.R := by
      rw [← symmDiff_eq_union_of_disjoint P.disj_2R.symm, symmDiff_symmDiff_cancel_right]
    rw [h1, symmDiff_comm, symmDiff_eq_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨P.disj_1R, P.disj_2R⟩), P.union_eq]
  refine ⟨Finset.mem_univ _, hsyn1, rfl, hcard, ?_⟩
  refine ⟨by rw [hdiff]; exact C.minLogical_inKer, ?_⟩
  rw [CSSCode.barLClass, C.classOf_eq_iff, hdiff, symmDiff_self_empty]
  exact C.empty_mem_stabX

/-- Boundary-only trajectory associated to a pair `(A, B)`. -/
def boundaryTraj (K : ℕ) (AB : Finset (Fin n) × Finset (Fin n)) : Fin n → Fin (K + 1) → Bool :=
  fun q t =>
    if t = 0 then decide (q ∈ AB.1)
    else if t = Fin.last K then decide (q ∈ AB.2)
    else false

/-- Canonical bijection between `leadBoundaryPairs C P ℓ` and minimum-weight compatible trajectories
in `witnessRecord P K` for ANY horizon `K ≥ 2`. -/
lemma leadTraj_equiv_pairs {K : ℕ} (hK : 2 ≤ K) (ℓ : C.LogicalClass) :
    let leadSet := Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
      cssSyndromeRecord C Z = witnessRecord P K ∧
      cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ ∧
      trajWeight Z = C.halfDist + 1
    leadSet.card = cssMult C P ℓ ∧
    ∀ Z ∈ leadSet, isCSSDeadTimeTraj Z := by
  dsimp only
  set leadSet := Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
    cssSyndromeRecord C Z = witnessRecord P K ∧
    cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ ∧
    trajWeight Z = C.halfDist + 1
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hbt_supp : ∀ (AB : Finset (Fin n) × Finset (Fin n)),
      roundSupp (boundaryTraj K AB) 0 = AB.1 ∧
      roundSupp (boundaryTraj K AB) (Fin.last K) = AB.2 ∧
      (∀ t ∈ interiorRounds K, roundSupp (boundaryTraj K AB) t = ∅) := by
    intro AB
    refine ⟨?_, ?_, ?_⟩
    · ext q; simp [roundSupp, boundaryTraj]
    · ext q; simp [roundSupp, boundaryTraj, h0ne.symm]
    · intro t ht
      have ht0 := (Finset.mem_filter.mp ht).2.1
      have htL := (Finset.mem_filter.mp ht).2.2
      ext q; simp [roundSupp, boundaryTraj, ht0, htL]
  have hbt_term : ∀ (AB : Finset (Fin n) × Finset (Fin n)),
      terminalErr (boundaryTraj K AB) = symmDiff AB.1 AB.2 := by
    intro AB
    have hs := hbt_supp AB
    unfold terminalErr
    have huniv : (Finset.univ : Finset (Fin (K + 1))) =
        insert 0 (insert (Fin.last K) (interiorRounds K)) := by
      ext t; simp [interiorRounds]; tauto
    have h0not : (0 : Fin (K + 1)) ∉ insert (Fin.last K) (interiorRounds K) := by
      simp [interiorRounds, h0ne]
    have hLnot : Fin.last K ∉ interiorRounds K := by simp [interiorRounds]
    have hint0 : totalSymmDiff (interiorRounds K) (roundSupp (boundaryTraj K AB)) = ∅ := by
      ext q; simp only [totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have hf : (interiorRounds K).filter (fun t => q ∈ roundSupp (boundaryTraj K AB) t) = ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro ht; rw [hs.2.2 t ht]; exact Finset.notMem_empty q
      rw [hf]; simp
    rw [huniv, totalSymmDiff_insert h0not, totalSymmDiff_insert hLnot, hs.1, hs.2.1, hint0,
      symmDiff_empty_right]
  have hadm_all : ∀ Z ∈ leadSet, isCSSDeadTimeTraj Z := by
    intro Z hZ
    rcases (Finset.mem_filter.mp hZ).2 with ⟨hrec, _, hmin⟩
    have hno := (css_stage2_stage3_classification C P hK hrec hmin).1
    intro q
    have hsub : wordSupport (Z q) ⊆ {0, Fin.last K} := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      have hqt : q ∈ roundSupp Z t := by simpa [wordSupport, roundSupp] using ht
      rw [hno t (by simp [interiorRounds, hnot.1, hnot.2])] at hqt
      exact Finset.notMem_empty q hqt
    have hcard_le : (wordSupport (Z q)).card ≤ 2 := by
      calc (wordSupport (Z q)).card ≤ ({0, Fin.last K} : Finset (Fin (K + 1))).card :=
            Finset.card_le_card hsub
        _ = 2 := Finset.card_pair h0ne
    by_cases h0 : (wordSupport (Z q)).card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · by_cases h1 : (wordSupport (Z q)).card = 1
      · exact Or.inr (Or.inl h1)
      · have h2 : (wordSupport (Z q)).card = ({0, Fin.last K} : Finset (Fin (K + 1))).card := by
          rw [Finset.card_pair h0ne]; omega
        exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hsub h2.ge))
  refine ⟨?_, hadm_all⟩
  unfold cssMult
  symm
  refine Finset.card_bij (fun AB _ => boundaryTraj K AB) ?_ ?_ ?_
  · intro AB hAB
    rcases (Finset.mem_filter.mp hAB).2 with ⟨hs1, hs2, hcard, hker, hcls⟩
    have hs := hbt_supp AB
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · funext t
      by_cases ht0 : t = 0
      · subst ht0; simp [cssSyndromeRecord, witnessRecord, hs.1, hs1]
      · by_cases htL : t = Fin.last K
        · subst htL; simp [cssSyndromeRecord, witnessRecord, h0ne.symm, hs.2.1, hs2]
        · simp [cssSyndromeRecord, witnessRecord, ht0, htL,
            hs.2.2 t (by simp [interiorRounds, ht0, htL]),
            (C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty]
    · unfold cssTrajClass
      dsimp only
      have hker' : C.inKer (symmDiff (terminalErr (boundaryTraj K AB)) (P.S₁ ∪ P.S₂)) := by
        rw [hbt_term]; exact hker
      rw [dif_pos hker', Option.some.injEq]
      rw [← hcls, C.classOf_eq_iff, hbt_term, symmDiff_self_empty]
      exact C.empty_mem_stabX
    · unfold trajWeight
      dsimp only
      rw [hs.1, hs.2.1, Finset.sum_eq_zero (fun t ht => by rw [hs.2.2 t ht, Finset.card_empty]),
        add_zero]
      exact hcard
  · intro AB₁ _ AB₂ _ heq
    dsimp only at heq
    have h1 : AB₁.1 = AB₂.1 := by rw [← (hbt_supp AB₁).1, heq, (hbt_supp AB₂).1]
    have h2 : AB₁.2 = AB₂.2 := by rw [← (hbt_supp AB₁).2.1, heq, (hbt_supp AB₂).2.1]
    exact Prod.ext h1 h2
  · intro Z hZ
    rcases (Finset.mem_filter.mp hZ).2 with ⟨hrec, hcls, hmin⟩
    have hno := (css_stage2_stage3_classification C P hK hrec hmin).1
    have hZ_eq : boundaryTraj K (roundSupp Z 0, roundSupp Z (Fin.last K)) = Z := by
      funext q t
      by_cases ht0 : t = 0
      · subst ht0; simp [boundaryTraj, roundSupp]
      · by_cases htL : t = Fin.last K
        · subst htL; simp [boundaryTraj, roundSupp, h0ne.symm]
        · simp only [boundaryTraj, if_neg ht0, if_neg htL]
          have hq := hno t (by simp [interiorRounds, ht0, htL])
          cases hzt : Z q t
          · rfl
          · exfalso
            have hmem : q ∈ roundSupp Z t := by simp [roundSupp, hzt]
            rw [hq] at hmem; exact Finset.notMem_empty q hmem
    refine ⟨(roundSupp Z 0, roundSupp Z (Fin.last K)), ?_, hZ_eq⟩
    rw [leadBoundaryPairs, Finset.mem_filter]
    have hdec := witness_compatible_decomp C P hK hrec
    have hterm_eq : terminalErr Z = symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K)) := by
      have h := hbt_term (roundSupp Z 0, roundSupp Z (Fin.last K))
      rwa [hZ_eq] at h
    refine ⟨Finset.mem_univ _, (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hdec.1,
      (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hdec.2.1, ?_, ?_⟩
    · unfold trajWeight at hmin
      rw [Finset.sum_eq_zero (fun t ht => by rw [hno t ht, Finset.card_empty]), add_zero] at hmin
      exact hmin
    · have hker' : C.inKer (symmDiff (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))) (P.S₁ ∪ P.S₂)) := by
        rw [← hterm_eq]; exact hdec.2.2.2.2.2
      refine ⟨hker', ?_⟩
      unfold cssTrajClass at hcls
      rw [dif_pos hdec.2.2.2.2.2, Option.some.injEq] at hcls
      rw [← hcls, C.classOf_eq_iff, hterm_eq, symmDiff_self_empty]
      exact C.empty_mem_stabX

/-- For every logical class `ℓ ∉ {0, ℓ(Lbar)}`, `N_ℓ = 0`. -/
theorem cssMult_other_eq_zero (ℓ : C.LogicalClass)
    (h0 : ℓ ≠ C.zeroClass) (hL : ℓ ≠ C.barLClass) :
    cssMult C P ℓ = 0 := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  rw [← (leadTraj_equiv_pairs C P h2 ℓ).1]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Z _ hcond
  rcases hcond with ⟨hrec, hcls, hmin⟩
  have hst := (css_stage2_stage3_classification C P h2 hrec hmin).2.2 ℓ hcls h0
  exact hL hst.1

/-- Limiting recurrence threshold `v_* = N₀ / (N₀ + N_{ℓ(Lbar)}) ∈ (0, 1)`. -/
noncomputable def cssLimitingThreshold : ℝ :=
  (cssMult C P C.zeroClass : ℝ) /
    ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ))

lemma cssLimitingThreshold_mem_Ioo :
    cssLimitingThreshold C P ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold cssLimitingThreshold
  have h0 : (0 : ℝ) < cssMult C P C.zeroClass := by
    exact_mod_cast (by have := cssMult_zero_pos C P; omega : 0 < cssMult C P C.zeroClass)
  have hL : (0 : ℝ) < cssMult C P C.barLClass := by
    exact_mod_cast (by have := cssMult_barL_pos C P; omega : 0 < cssMult C P C.barLClass)
  constructor
  · exact div_pos h0 (add_pos h0 hL)
  · rw [div_lt_one (add_pos h0 hL)]; linarith

/-- Subleading trajectories for `witnessRecord P K` in class `ℓ` (those with `trajWeight ≥ m + 2`). -/
def subleadTrajs (K : ℕ) (ℓ : C.LogicalClass) : Finset (Fin n → Fin (K + 1) → Bool) :=
  Finset.univ.filter fun Z =>
    cssSyndromeRecord C Z = witnessRecord P K ∧
    cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ ∧
    isCSSDeadTimeTraj Z ∧
    C.halfDist + 2 ≤ trajWeight Z

/-- Rescaled probability contribution `p^{-(m+2)} · P(Z)` of a single subleading dead-time
trajectory `Z` (`trajWeight Z ≥ m + 2`), polynomial in `(p, v)`. -/
def subleadTerm (K : ℕ) (Z : Fin n → Fin (K + 1) → Bool) (p v : ℝ) : ℝ :=
  let A := roundSupp Z 0
  let B := roundSupp Z (Fin.last K)
  p ^ (trajWeight Z - (C.halfDist + 2)) *
  (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) *
  (1 - v) ^ (symmDiff A B).card *
  v ^ (A ∩ B).card

/-- Exact polynomial decomposition of `cssWitnessMass C P K p v ℓ`:
* `ℓ = 0`: `N₀ p^{m+1} (1 - (K+1)p + pv)^{n-(m+1)} (1 - v)^{m+1} + p^{m+2} ∑_{sub} subleadTerm`
* `ℓ = ℓ(Lbar)`: `N_{ℓ(Lbar)} p^{m+1} (1 - (K+1)p + pv)^{n-(m+1)} v (1 - v)^m + p^{m+2} ∑_{sub} subleadTerm`
* `ℓ ∉ {0, ℓ(Lbar)}`: `p^{m+2} ∑_{sub} subleadTerm`. -/
theorem cssWitnessMass_exact_decomp {K : ℕ} (hK : 2 ≤ K) (p v : ℝ) (ℓ : C.LogicalClass) :
    cssWitnessMass C P K p v ℓ =
      (if ℓ = C.zeroClass then
          (cssMult C P C.zeroClass : ℝ) * p ^ (C.halfDist + 1) *
            (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * (1 - v) ^ (C.halfDist + 1)
       else if ℓ = C.barLClass then
          (cssMult C P C.barLClass : ℝ) * p ^ (C.halfDist + 1) *
            (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * (1 - v) ^ C.halfDist * v
       else 0) +
      p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p v := by
  unfold cssWitnessMass
  set S_all := Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
    cssSyndromeRecord C Z = witnessRecord P K ∧ cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ
  set S_lead := Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
    cssSyndromeRecord C Z = witnessRecord P K ∧
    cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ ∧
    trajWeight Z = C.halfDist + 1
  set S_sub := subleadTrajs C P K ℓ
  have hdisj : Disjoint S_lead S_sub := by
    rw [Finset.disjoint_left]; intro Z h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2.2.2
    have hm2 := (Finset.mem_filter.mp h2).2.2.2.2
    omega
  have hsub : S_lead ∪ S_sub ⊆ S_all := by
    intro Z hZ
    rcases Finset.mem_union.mp hZ with h1 | h2
    · rcases (Finset.mem_filter.mp h1).2 with ⟨hr, hc, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hc⟩
    · rcases (Finset.mem_filter.mp h2).2 with ⟨hr, hc, _, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hc⟩
  have hsplit : ∑ Z ∈ S_all, multiWordProb p (cssDeadTimeRet K v) Z =
      (∑ Z ∈ S_lead, multiWordProb p (cssDeadTimeRet K v) Z) +
      (∑ Z ∈ S_sub, multiWordProb p (cssDeadTimeRet K v) Z) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset hsub fun Z hZ hnot => ?_
    rcases (Finset.mem_filter.mp hZ).2 with ⟨hrec, hcls⟩
    by_cases hadm : isCSSDeadTimeTraj Z
    · exfalso
      have hge := (css_stage1_interior_subleading C P hK hrec).1
      by_cases heq : trajWeight Z = C.halfDist + 1
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrec, hcls, heq⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hrec, hcls, hadm, by omega⟩))
    · exact multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p v hadm
  rw [hsplit]
  -- Evaluate the subleading sum.
  have hsub_eval : ∑ Z ∈ S_sub, multiWordProb p (cssDeadTimeRet K v) Z =
      p ^ (C.halfDist + 2) * ∑ Z ∈ S_sub, subleadTerm C K Z p v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    rcases (Finset.mem_filter.mp hZ).2 with ⟨_, _, hadm, hge⟩
    have hex := (multiWordProb_cssDeadTime_exact hK p v hadm).2.2.2
    rw [hex]
    unfold subleadTerm
    unfold trajWeight at hge ⊢
    have hpow : C.halfDist + 2 +
        ((roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card +
          ∑ t ∈ interiorRounds K, (roundSupp Z t).card - (C.halfDist + 2)) =
        (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card +
          ∑ t ∈ interiorRounds K, (roundSupp Z t).card := by omega
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, hpow]
  rw [hsub_eval]
  congr 1
  -- Evaluate the leading sum via `leadTraj_equiv_pairs` and Stages 2 & 3!
  have hle := leadTraj_equiv_pairs C P hK ℓ
  by_cases hℓ0 : ℓ = C.zeroClass
  · subst hℓ0
    rw [if_pos rfl]
    have hconst : ∀ Z ∈ S_lead, multiWordProb p (cssDeadTimeRet K v) Z =
        p ^ (C.halfDist + 1) * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) *
        (1 - v) ^ (C.halfDist + 1) := by
      intro Z hZ
      rcases (Finset.mem_filter.mp hZ).2 with ⟨hrec, hcls, hmin⟩
      have hadm := hle.2 Z hZ
      have hst := (css_stage2_stage3_classification C P hK hrec hmin).2.1 hcls
      have hex := (multiWordProb_cssDeadTime_exact hK p v hadm).2.2.2
      have hno := (css_stage2_stage3_classification C P hK hrec hmin).1
      have hint0 : ∑ t ∈ interiorRounds K, (roundSupp Z t).card = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [hno t ht, Finset.card_empty]
      rw [hex, hint0, add_zero, hst.1, hst.2.1, hst.2.2, pow_zero, mul_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hle.1]
    ring
  · rw [if_neg hℓ0]
    by_cases hℓL : ℓ = C.barLClass
    · subst hℓL
      rw [if_pos rfl]
      have hconst : ∀ Z ∈ S_lead, multiWordProb p (cssDeadTimeRet K v) Z =
          p ^ (C.halfDist + 1) * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) *
          (1 - v) ^ C.halfDist * v := by
        intro Z hZ
        rcases (Finset.mem_filter.mp hZ).2 with ⟨hrec, hcls, hmin⟩
        have hadm := hle.2 Z hZ
        have hst := (css_stage2_stage3_classification C P hK hrec hmin).2.2 C.barLClass hcls hℓ0
        have hex := (multiWordProb_cssDeadTime_exact hK p v hadm).2.2.2
        have hno := (css_stage2_stage3_classification C P hK hrec hmin).1
        have hint0 : ∑ t ∈ interiorRounds K, (roundSupp Z t).card = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hno t ht, Finset.card_empty]
        rw [hex, hint0, add_zero, hst.2.1, hst.2.2.1, hst.2.2.2, pow_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hle.1]
      ring
    · rw [if_neg hℓL]
      have hcard0 : S_lead.card = 0 := by rw [hle.1, cssMult_other_eq_zero C P ℓ hℓ0 hℓL]
      rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty]

/-! ### 6. Uniform polynomial & derivative bounds (Stage 4 engine) -/

lemma subleadTerm_mem_Icc {K : ℕ} {Z : Fin n → Fin (K + 1) → Bool}
    {p v : ℝ} (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ subleadTerm C K Z p v ∧ subleadTerm C K Z p v ≤ 1 := by
  have hp1 : p ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    nlinarith
  have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p + p * v := by nlinarith
  have ha1 : 1 - ((K : ℝ) + 1) * p + p * v ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    nlinarith
  unfold subleadTerm
  constructor
  · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg ha0 _))
      (pow_nonneg (sub_nonneg.mpr hv1) _)) (pow_nonneg hv0 _)
  · calc p ^ (trajWeight Z - (C.halfDist + 2)) *
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) *
        (1 - v) ^ (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card *
        v ^ (roundSupp Z 0 ∩ roundSupp Z (Fin.last K)).card
        ≤ 1 * 1 * 1 * 1 := by
          have h1 : p ^ (trajWeight Z - (C.halfDist + 2)) ≤ 1 := pow_le_one₀ hp0 hp1
          have h2 : (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) ≤ 1 := pow_le_one₀ ha0 ha1
          have h3 : (1 - v) ^ (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card ≤ 1 :=
            pow_le_one₀ (sub_nonneg.mpr hv1) (by linarith)
          have h4 : v ^ (roundSupp Z 0 ∩ roundSupp Z (Fin.last K)).card ≤ 1 := pow_le_one₀ hv0 hv1
          have hp2 : 0 ≤ p ^ (trajWeight Z - (C.halfDist + 2)) *
              (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) :=
            mul_nonneg (pow_nonneg hp0 _) (pow_nonneg ha0 _)
          have hp3 : 0 ≤ p ^ (trajWeight Z - (C.halfDist + 2)) *
              (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) *
              (1 - v) ^ (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card :=
            mul_nonneg hp2 (pow_nonneg (sub_nonneg.mpr hv1) _)
          have h12 : p ^ (trajWeight Z - (C.halfDist + 2)) *
              (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) ≤ 1 * 1 :=
            mul_le_mul h1 h2 (pow_nonneg ha0 _) zero_le_one
          have h123 : p ^ (trajWeight Z - (C.halfDist + 2)) *
              (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) *
              (1 - v) ^ (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card ≤ 1 * 1 * 1 :=
            mul_le_mul h12 h3 (pow_nonneg (sub_nonneg.mpr hv1) _) (by norm_num)
          exact mul_le_mul h123 h4 (pow_nonneg hv0 _) (by norm_num)
      _ = 1 := by ring

/-- Derivative bound for a single polynomial monomial `v ↦ c * (1 - (K+1)p + pv)^a * (1 - v)^b * v^e`
on `[0, 1]` when `0 ≤ p` and `(K + 1) p ≤ 1`. -/
private lemma hasDerivAt_monomial_bound {K : ℕ} (a b e : ℕ) (c p v : ℝ)
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ d : ℝ,
      HasDerivAt (fun x : ℝ => c * (1 - ((K : ℝ) + 1) * p + p * x) ^ a * (1 - x) ^ b * x ^ e) d v ∧
      |d| ≤ |c| * ((a : ℝ) + (b : ℝ) + (e : ℝ)) := by
  have hp1 : p ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    nlinarith
  have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p + p * v := by nlinarith
  have ha1 : 1 - ((K : ℝ) + 1) * p + p * v ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    nlinarith
  have hlin : HasDerivAt (fun x : ℝ => 1 - ((K : ℝ) + 1) * p + p * x) p v := by
    have h1 : HasDerivAt (fun x : ℝ => (1 - ((K : ℝ) + 1) * p) + p * x) (0 + p * 1) v :=
      (hasDerivAt_const v (1 - ((K : ℝ) + 1) * p)).add ((hasDerivAt_id v).const_mul p)
    exact h1.congr_deriv (by ring)
  have hf1 : HasDerivAt (fun x : ℝ => (1 - ((K : ℝ) + 1) * p + p * x) ^ a)
      ((a : ℝ) * (1 - ((K : ℝ) + 1) * p + p * v) ^ (a - 1) * p) v :=
    hlin.pow a
  have hf2 : HasDerivAt (fun x : ℝ => (1 - x) ^ b)
      ((b : ℝ) * (1 - v) ^ (b - 1) * (-1)) v := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
      simpa using (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)
    exact hsub.pow b
  have hf3 : HasDerivAt (fun x : ℝ => x ^ e) ((e : ℝ) * v ^ (e - 1)) v := by
    simpa using (hasDerivAt_id v).pow e
  have h12 := (hf1.const_mul c).mul hf2
  have h123 := h12.mul hf3
  refine ⟨_, h123, ?_⟩
  set A := 1 - ((K : ℝ) + 1) * p + p * v
  have hA_abs : ∀ k : ℕ, |A ^ k| ≤ 1 := fun k => by
    rw [abs_of_nonneg (pow_nonneg ha0 k)]; exact pow_le_one₀ ha0 ha1
  have h1v_abs : ∀ k : ℕ, |(1 - v) ^ k| ≤ 1 := fun k => by
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hv1) k)]
    exact pow_le_one₀ (sub_nonneg.mpr hv1) (by linarith)
  have hv_abs : ∀ k : ℕ, |v ^ k| ≤ 1 := fun k => by
    rw [abs_of_nonneg (pow_nonneg hv0 k)]; exact pow_le_one₀ hv0 hv1
  have hp_abs : |p| ≤ 1 := by rw [abs_of_nonneg hp0]; exact hp1
  have hterm1 : |c * ((a : ℝ) * A ^ (a - 1) * p) * (1 - v) ^ b * v ^ e| ≤ |c| * (a : ℝ) := by
    simp only [abs_mul, Nat.abs_cast]
    have hprod1 : |A ^ (a - 1)| * |p| ≤ 1 := by
      simpa using mul_le_mul (hA_abs (a - 1)) hp_abs (abs_nonneg _) zero_le_one
    have hprod2 : |A ^ (a - 1)| * |p| * |(1 - v) ^ b| ≤ 1 := by
      simpa using mul_le_mul hprod1 (h1v_abs b) (abs_nonneg _) zero_le_one
    have hprod3 : |A ^ (a - 1)| * |p| * |(1 - v) ^ b| * |v ^ e| ≤ 1 := by
      simpa using mul_le_mul hprod2 (hv_abs e) (abs_nonneg _) zero_le_one
    calc |c| * ((a : ℝ) * |A ^ (a - 1)| * |p|) * |(1 - v) ^ b| * |v ^ e|
        = (|c| * (a : ℝ)) * (|A ^ (a - 1)| * |p| * |(1 - v) ^ b| * |v ^ e|) := by ring
      _ ≤ (|c| * (a : ℝ)) * 1 := mul_le_mul_of_nonneg_left hprod3 (by positivity)
      _ = |c| * (a : ℝ) := mul_one _
  have hterm2 : |c * A ^ a * ((b : ℝ) * (1 - v) ^ (b - 1) * -1) * v ^ e| ≤ |c| * (b : ℝ) := by
    simp only [abs_mul, abs_neg, abs_one, mul_one, Nat.abs_cast]
    have hprod1 : |A ^ a| * |(1 - v) ^ (b - 1)| ≤ 1 := by
      simpa using mul_le_mul (hA_abs a) (h1v_abs (b - 1)) (abs_nonneg _) zero_le_one
    have hprod2 : |A ^ a| * |(1 - v) ^ (b - 1)| * |v ^ e| ≤ 1 := by
      simpa using mul_le_mul hprod1 (hv_abs e) (abs_nonneg _) zero_le_one
    calc |c| * |A ^ a| * ((b : ℝ) * |(1 - v) ^ (b - 1)|) * |v ^ e|
        = (|c| * (b : ℝ)) * (|A ^ a| * |(1 - v) ^ (b - 1)| * |v ^ e|) := by ring
      _ ≤ (|c| * (b : ℝ)) * 1 := mul_le_mul_of_nonneg_left hprod2 (by positivity)
      _ = |c| * (b : ℝ) := mul_one _
  have hterm3 : |c * A ^ a * (1 - v) ^ b * ((e : ℝ) * v ^ (e - 1))| ≤ |c| * (e : ℝ) := by
    simp only [abs_mul, Nat.abs_cast]
    have hprod1 : |A ^ a| * |(1 - v) ^ b| ≤ 1 := by
      simpa using mul_le_mul (hA_abs a) (h1v_abs b) (abs_nonneg _) zero_le_one
    have hprod2 : |A ^ a| * |(1 - v) ^ b| * |v ^ (e - 1)| ≤ 1 := by
      simpa using mul_le_mul hprod1 (hv_abs (e - 1)) (abs_nonneg _) zero_le_one
    calc |c| * |A ^ a| * |(1 - v) ^ b| * ((e : ℝ) * |v ^ (e - 1)|)
        = (|c| * (e : ℝ)) * (|A ^ a| * |(1 - v) ^ b| * |v ^ (e - 1)|) := by ring
      _ ≤ (|c| * (e : ℝ)) * 1 := mul_le_mul_of_nonneg_left hprod2 (by positivity)
      _ = |c| * (e : ℝ) := mul_one _
  simp only [Pi.mul_apply]
  have hsplit : ((c * ((a : ℝ) * A ^ (a - 1) * p) * (1 - v) ^ b +
      c * A ^ a * ((b : ℝ) * (1 - v) ^ (b - 1) * -1)) * v ^ e +
      c * A ^ a * (1 - v) ^ b * ((e : ℝ) * v ^ (e - 1))) =
      c * ((a : ℝ) * A ^ (a - 1) * p) * (1 - v) ^ b * v ^ e +
      c * A ^ a * ((b : ℝ) * (1 - v) ^ (b - 1) * -1) * v ^ e +
      c * A ^ a * (1 - v) ^ b * ((e : ℝ) * v ^ (e - 1)) := by ring
  rw [hsplit]
  calc |c * ((a : ℝ) * A ^ (a - 1) * p) * (1 - v) ^ b * v ^ e +
        c * A ^ a * ((b : ℝ) * (1 - v) ^ (b - 1) * -1) * v ^ e +
        c * A ^ a * (1 - v) ^ b * ((e : ℝ) * v ^ (e - 1))|
      ≤ |c * ((a : ℝ) * A ^ (a - 1) * p) * (1 - v) ^ b * v ^ e +
        c * A ^ a * ((b : ℝ) * (1 - v) ^ (b - 1) * -1) * v ^ e| +
        |c * A ^ a * (1 - v) ^ b * ((e : ℝ) * v ^ (e - 1))| := abs_add_le _ _
    _ ≤ |c * ((a : ℝ) * A ^ (a - 1) * p) * (1 - v) ^ b * v ^ e| +
        |c * A ^ a * ((b : ℝ) * (1 - v) ^ (b - 1) * -1) * v ^ e| +
        |c * A ^ a * (1 - v) ^ b * ((e : ℝ) * v ^ (e - 1))| := by
          linarith [abs_add_le (c * ((a : ℝ) * A ^ (a - 1) * p) * (1 - v) ^ b * v ^ e)
            (c * A ^ a * ((b : ℝ) * (1 - v) ^ (b - 1) * -1) * v ^ e)]
    _ ≤ |c| * (a : ℝ) + |c| * (b : ℝ) + |c| * (e : ℝ) := by linarith
    _ = |c| * ((a : ℝ) + (b : ℝ) + (e : ℝ)) := by ring

/-- Explicit uniform remainder bound for the `O(p^{m+2})` expansions of `W_ℓ(p, v)` (Main Eq. (3)
& SI Section A.5): valid for ALL `p ∈ [0, 1/(K+1)]`, `v ∈ [0, 1]`, and ALL `ℓ ∈ ker H_Z / S_X`. -/
theorem cssWitnessMass_uniform_expansion {K : ℕ} (hK : 2 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p v : ℝ, 0 ≤ p → ((K : ℝ) + 1) * p ≤ 1 → 0 ≤ v → v ≤ 1 →
      |cssWitnessMass C P K p v C.zeroClass -
        (cssMult C P C.zeroClass : ℝ) * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1)| ≤
          M * p ^ (C.halfDist + 2) ∧
      |cssWitnessMass C P K p v C.barLClass -
        (cssMult C P C.barLClass : ℝ) * p ^ (C.halfDist + 1) * v * (1 - v) ^ C.halfDist| ≤
          M * p ^ (C.halfDist + 2) ∧
      (∀ ℓ : C.LogicalClass, ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
        0 ≤ cssWitnessMass C P K p v ℓ ∧ cssWitnessMass C P K p v ℓ ≤ M * p ^ (C.halfDist + 2)) := by
  let N0 : ℝ := cssMult C P C.zeroClass
  let N1 : ℝ := cssMult C P C.barLClass
  let M : ℝ := (N0 + N1) * (n : ℝ) * ((K : ℝ) + 1) + (2 ^ (n * (K + 1)) : ℝ)
  refine ⟨M, by positivity, fun p v hp0 hpK hv0 hv1 => ?_⟩
  -- Key Bernoulli-type inequality: `1 - (n - (m+1)) * ((K+1) p) ≤ (1 - (K+1)p + pv)^(n - (m+1)) ≤ 1`.
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p + p * v := by nlinarith
  have ha1 : 1 - ((K : ℝ) + 1) * p + p * v ≤ 1 := by nlinarith
  have hbern : ∀ k : ℕ, 1 - (k : ℝ) * (((K : ℝ) + 1) * p) ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ k ∧
      (1 - ((K : ℝ) + 1) * p + p * v) ^ k ≤ 1 := by
    intro k
    refine ⟨?_, pow_le_one₀ ha0 ha1⟩
    have hstep : 1 - ((K : ℝ) + 1) * p ≤ 1 - ((K : ℝ) + 1) * p + p * v := by nlinarith
    have hpow : (1 - ((K : ℝ) + 1) * p) ^ k ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ k :=
      pow_le_pow_left₀ (by linarith) hstep k
    have hber : 1 + (k : ℝ) * (-(((K : ℝ) + 1) * p)) ≤ (1 + (-(((K : ℝ) + 1) * p))) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have hpow_eq : (1 + (-(((K : ℝ) + 1) * p))) ^ k = (1 - ((K : ℝ) + 1) * p) ^ k := by ring_nf
    linarith
  have habs_a : |(1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1| ≤
      (n : ℝ) * ((K : ℝ) + 1) * p := by
    have hb := hbern (n - (C.halfDist + 1))
    have hle_n : ((n - (C.halfDist + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n _
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ ((K : ℝ) + 1) * p by positivity) (sub_nonneg.mpr hle_n)]
    · linarith [show (0 : ℝ) ≤ (n : ℝ) * ((K : ℝ) + 1) * p by positivity]
  have hsub_bound : ∀ ℓ : C.LogicalClass,
      0 ≤ ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p v ∧
      ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p v ≤ (2 ^ (n * (K + 1)) : ℝ) := by
    intro ℓ
    constructor
    · exact Finset.sum_nonneg fun Z _ => (subleadTerm_mem_Icc C hp0 hpK hv0 hv1).1
    · calc ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p v
          ≤ ∑ _Z ∈ subleadTrajs C P K ℓ, (1 : ℝ) :=
            Finset.sum_le_sum fun Z _ => (subleadTerm_mem_Icc C hp0 hpK hv0 hv1).2
        _ = ((subleadTrajs C P K ℓ).card : ℝ) := by simp
        _ ≤ ((Finset.univ : Finset (Fin n → Fin (K + 1) → Bool)).card : ℝ) := by
            exact_mod_cast Finset.card_le_univ _
        _ = (2 ^ (n * (K + 1)) : ℝ) := by
            simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat]
            rw [← pow_mul, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · -- Class `0`
    rw [cssWitnessMass_exact_decomp C P hK p v C.zeroClass, if_pos rfl]
    have hsb := hsub_bound C.zeroClass
    have hrew : N0 * p ^ (C.halfDist + 1) *
          (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * (1 - v) ^ (C.halfDist + 1) +
        p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v -
        N0 * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) =
        N0 * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) *
          ((1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1) +
        p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v := by
      ring
    rw [hrew]
    calc |N0 * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) *
            ((1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1) +
          p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v|
        ≤ |N0 * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) *
            ((1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1)| +
          |p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v| :=
            abs_add_le _ _
      _ ≤ N0 * p ^ (C.halfDist + 1) * 1 * ((n : ℝ) * ((K : ℝ) + 1) * p) +
          p ^ (C.halfDist + 2) * (2 ^ (n * (K + 1)) : ℝ) := by
            have h1 : |N0 * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) *
                ((1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1)| ≤
                N0 * p ^ (C.halfDist + 1) * 1 * ((n : ℝ) * ((K : ℝ) + 1) * p) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N0),
                abs_of_nonneg (pow_nonneg hp0 _),
                abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hv1) _)]
              have h1v : (1 - v) ^ (C.halfDist + 1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hv1) (by linarith)
              have hle1 : N0 * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) ≤
                  N0 * p ^ (C.halfDist + 1) * 1 :=
                mul_le_mul_of_nonneg_left h1v (by positivity)
              exact mul_le_mul hle1 habs_a (abs_nonneg _) (by positivity)
            have h2 : |p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v| ≤
                p ^ (C.halfDist + 2) * (2 ^ (n * (K + 1)) : ℝ) := by
              rw [abs_of_nonneg (mul_nonneg (pow_nonneg hp0 _) hsb.1)]
              exact mul_le_mul_of_nonneg_left hsb.2 (pow_nonneg hp0 _)
            linarith
      _ ≤ M * p ^ (C.halfDist + 2) := by
            have hpow : p ^ (C.halfDist + 1) * p = p ^ (C.halfDist + 2) := (pow_succ p _).symm
            have hnn : 0 ≤ N1 * (n : ℝ) * ((K : ℝ) + 1) * p ^ (C.halfDist + 2) := by positivity
            dsimp only [M]
            calc N0 * p ^ (C.halfDist + 1) * 1 * ((n : ℝ) * ((K : ℝ) + 1) * p) +
                  p ^ (C.halfDist + 2) * (2 ^ (n * (K + 1)) : ℝ)
                = (N0 * (n : ℝ) * ((K : ℝ) + 1) + (2 ^ (n * (K + 1)) : ℝ)) * p ^ (C.halfDist + 2) := by
                  rw [← hpow]; ring
              _ ≤ ((N0 + N1) * (n : ℝ) * ((K : ℝ) + 1) + (2 ^ (n * (K + 1)) : ℝ)) * p ^ (C.halfDist + 2) := by
                  linarith
  · -- Class `ℓ(Lbar)`
    rw [cssWitnessMass_exact_decomp C P hK p v C.barLClass, if_neg C.barLClass_ne_zeroClass, if_pos rfl]
    have hsb := hsub_bound C.barLClass
    have hrew : N1 * p ^ (C.halfDist + 1) *
          (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * (1 - v) ^ C.halfDist * v +
        p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v -
        N1 * p ^ (C.halfDist + 1) * v * (1 - v) ^ C.halfDist =
        N1 * p ^ (C.halfDist + 1) * (v * (1 - v) ^ C.halfDist) *
          ((1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1) +
        p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v := by
      ring
    rw [hrew]
    calc |N1 * p ^ (C.halfDist + 1) * (v * (1 - v) ^ C.halfDist) *
            ((1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1) +
          p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v|
        ≤ |N1 * p ^ (C.halfDist + 1) * (v * (1 - v) ^ C.halfDist) *
            ((1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1)| +
          |p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v| :=
            abs_add_le _ _
      _ ≤ N1 * p ^ (C.halfDist + 1) * 1 * ((n : ℝ) * ((K : ℝ) + 1) * p) +
          p ^ (C.halfDist + 2) * (2 ^ (n * (K + 1)) : ℝ) := by
            have h1 : |N1 * p ^ (C.halfDist + 1) * (v * (1 - v) ^ C.halfDist) *
                ((1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) - 1)| ≤
                N1 * p ^ (C.halfDist + 1) * 1 * ((n : ℝ) * ((K : ℝ) + 1) * p) := by
              have hvpow : 0 ≤ v * (1 - v) ^ C.halfDist := mul_nonneg hv0 (pow_nonneg (sub_nonneg.mpr hv1) _)
              have hvpow1 : v * (1 - v) ^ C.halfDist ≤ 1 := by
                calc v * (1 - v) ^ C.halfDist ≤ 1 * 1 :=
                      mul_le_mul hv1 (pow_le_one₀ (sub_nonneg.mpr hv1) (by linarith))
                        (pow_nonneg (sub_nonneg.mpr hv1) _) zero_le_one
                  _ = 1 := one_mul 1
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N1),
                abs_of_nonneg (pow_nonneg hp0 _), abs_of_nonneg hvpow]
              have hle1 : N1 * p ^ (C.halfDist + 1) * (v * (1 - v) ^ C.halfDist) ≤
                  N1 * p ^ (C.halfDist + 1) * 1 :=
                mul_le_mul_of_nonneg_left hvpow1 (by positivity)
              exact mul_le_mul hle1 habs_a (abs_nonneg _) (by positivity)
            have h2 : |p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v| ≤
                p ^ (C.halfDist + 2) * (2 ^ (n * (K + 1)) : ℝ) := by
              rw [abs_of_nonneg (mul_nonneg (pow_nonneg hp0 _) hsb.1)]
              exact mul_le_mul_of_nonneg_left hsb.2 (pow_nonneg hp0 _)
            linarith
      _ ≤ M * p ^ (C.halfDist + 2) := by
            have hpow : p ^ (C.halfDist + 1) * p = p ^ (C.halfDist + 2) := (pow_succ p _).symm
            have hnn : 0 ≤ N0 * (n : ℝ) * ((K : ℝ) + 1) * p ^ (C.halfDist + 2) := by positivity
            dsimp only [M]
            calc N1 * p ^ (C.halfDist + 1) * 1 * ((n : ℝ) * ((K : ℝ) + 1) * p) +
                  p ^ (C.halfDist + 2) * (2 ^ (n * (K + 1)) : ℝ)
                = (N1 * (n : ℝ) * ((K : ℝ) + 1) + (2 ^ (n * (K + 1)) : ℝ)) * p ^ (C.halfDist + 2) := by
                  rw [← hpow]; ring
              _ ≤ ((N0 + N1) * (n : ℝ) * ((K : ℝ) + 1) + (2 ^ (n * (K + 1)) : ℝ)) * p ^ (C.halfDist + 2) := by
                  linarith
  · -- All other `2^k - 2` classes `ℓ ∉ {0, ℓ(Lbar)}`.
    intro ℓ hℓ0 hℓL
    rw [cssWitnessMass_exact_decomp C P hK p v ℓ, if_neg hℓ0, if_neg hℓL, zero_add]
    have hsb := hsub_bound ℓ
    refine ⟨mul_nonneg (pow_nonneg hp0 _) hsb.1, ?_⟩
    calc p ^ (C.halfDist + 2) * ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p v
        ≤ p ^ (C.halfDist + 2) * (2 ^ (n * (K + 1)) : ℝ) :=
          mul_le_mul_of_nonneg_left hsb.2 (pow_nonneg hp0 _)
      _ ≤ M * p ^ (C.halfDist + 2) := by
          dsimp only [M]
          have hnn : 0 ≤ (N0 + N1) * (n : ℝ) * ((K : ℝ) + 1) * p ^ (C.halfDist + 2) := by positivity
          linarith

/-! ### 7. Main Theorem 2 (`thm:css_universal`, Main Eq. (3)) -/

/-- Limiting rescaled margin `F₀(v) = (1 - v)^m ((N₀ + N_{ℓ(Lbar)}) v - N₀)`. -/
private def cssMarginF0 (v : ℝ) : ℝ :=
  (1 - v) ^ C.halfDist * (((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * v -
    (cssMult C P C.zeroClass : ℝ))

/-- Explicit derivative `F₀'(v)` of the limiting rescaled margin. -/
private def cssMarginF0' (v : ℝ) : ℝ :=
  (1 - v) ^ C.halfDist * ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) -
  (C.halfDist : ℝ) * (1 - v) ^ (C.halfDist - 1) *
    (((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * v -
      (cssMult C P C.zeroClass : ℝ))

/-- Subleading polynomial remainder `R_sub(p, v)` of the rescaled margin. -/
private def cssMarginRsub (K : ℕ) (p v : ℝ) : ℝ :=
  (∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v) -
  (∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v)

/-- Full rescaled polynomial margin `F(p, v) = (1 - (K+1)p + pv)^(n-(m+1)) F₀(v) + p R_sub(p, v)`. -/
private def cssMarginF (K : ℕ) (p v : ℝ) : ℝ :=
  (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * cssMarginF0 C P v +
  p * cssMarginRsub C P K p v

private lemma cssMarginF_eq {K : ℕ} (hK : 2 ≤ K) (p v : ℝ) :
    cssWitnessMass C P K p v C.barLClass - cssWitnessMass C P K p v C.zeroClass =
    p ^ (C.halfDist + 1) * cssMarginF C P K p v := by
  rw [cssWitnessMass_exact_decomp C P hK p v C.barLClass, if_neg C.barLClass_ne_zeroClass,
    if_pos rfl, cssWitnessMass_exact_decomp C P hK p v C.zeroClass, if_pos rfl]
  unfold cssMarginF cssMarginF0 cssMarginRsub
  have hpow1 : (1 - v) ^ (C.halfDist + 1) = (1 - v) ^ C.halfDist * (1 - v) := pow_succ _ _
  have hpow2 : p ^ (C.halfDist + 2) = p ^ (C.halfDist + 1) * p := pow_succ _ _
  rw [hpow1, hpow2]
  ring

private lemma cssMarginRsub_abs {K : ℕ} {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |cssMarginRsub C P K p v| ≤ 2 * (2 ^ (n * (K + 1)) : ℝ) := by
  have hbd : ∀ ℓ, |∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p v| ≤ (2 ^ (n * (K + 1)) : ℝ) := by
    intro ℓ
    have h0 : 0 ≤ ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p v :=
      Finset.sum_nonneg fun Z _ => (subleadTerm_mem_Icc C hp0 hpK hv0 hv1).1
    rw [abs_of_nonneg h0]
    calc ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p v
        ≤ ∑ _Z ∈ subleadTrajs C P K ℓ, (1 : ℝ) :=
          Finset.sum_le_sum fun Z _ => (subleadTerm_mem_Icc C hp0 hpK hv0 hv1).2
      _ = ((subleadTrajs C P K ℓ).card : ℝ) := by simp
      _ ≤ ((Finset.univ : Finset (Fin n → Fin (K + 1) → Bool)).card : ℝ) := by
          exact_mod_cast Finset.card_le_univ _
      _ = (2 ^ (n * (K + 1)) : ℝ) := by
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat]
          rw [← pow_mul, mul_comm]
  unfold cssMarginRsub
  calc |(∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v) -
        (∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v)|
      ≤ |∑ Z ∈ subleadTrajs C P K C.barLClass, subleadTerm C K Z p v| +
        |∑ Z ∈ subleadTrajs C P K C.zeroClass, subleadTerm C K Z p v| := abs_sub _ _
    _ ≤ (2 ^ (n * (K + 1)) : ℝ) + (2 ^ (n * (K + 1)) : ℝ) := add_le_add (hbd _) (hbd _)
    _ = 2 * (2 ^ (n * (K + 1)) : ℝ) := by ring

private lemma cssMarginF0_hasDerivAt (v : ℝ) :
    HasDerivAt (cssMarginF0 C P) (cssMarginF0' C P v) v := by
  let N0 : ℝ := cssMult C P C.zeroClass
  let N1 : ℝ := cssMult C P C.barLClass
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ C.halfDist)
      ((C.halfDist : ℝ) * (1 - v) ^ (C.halfDist - 1) * (-1)) v := by
    have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
      simpa using (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)
    exact hs.pow C.halfDist
  have h2 : HasDerivAt (fun x : ℝ => (N0 + N1) * x - N0) (N0 + N1) v := by
    have hsub : HasDerivAt (fun x : ℝ => (N0 + N1) * x - N0) ((N0 + N1) * 1 - 0) v :=
      ((hasDerivAt_id v).const_mul (N0 + N1)).sub (hasDerivAt_const v N0)
    exact hsub.congr_deriv (by ring)
  have hm := h1.mul h2
  convert hm using 1
  unfold cssMarginF0'; dsimp only [N0, N1]; ring

private lemma cssMarginF_deriv_bound {K : ℕ} {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ dF : ℝ, HasDerivAt (cssMarginF C P K p) dF v ∧
      |dF - (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * cssMarginF0' C P v| ≤
        ((n : ℝ) * ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) +
          2 * (2 ^ (n * (K + 1)) : ℝ) * (3 * (n : ℝ))) * p := by
  let N0 : ℝ := cssMult C P C.zeroClass
  let N1 : ℝ := cssMult C P C.barLClass
  have hN0_nn : 0 ≤ N0 := Nat.cast_nonneg _
  have hN1_nn : 0 ≤ N1 := Nat.cast_nonneg _
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hp1 : p ≤ 1 := by nlinarith
  have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p + p * v := by nlinarith
  have ha1 : 1 - ((K : ℝ) + 1) * p + p * v ≤ 1 := by nlinarith
  have hlin : HasDerivAt (fun x : ℝ => 1 - ((K : ℝ) + 1) * p + p * x) p v := by
    have hadd : HasDerivAt (fun x : ℝ => (1 - ((K : ℝ) + 1) * p) + p * x) (0 + p * 1) v :=
      (hasDerivAt_const v (1 - ((K : ℝ) + 1) * p)).add ((hasDerivAt_id v).const_mul p)
    exact hadd.congr_deriv (by ring)
  have ha_pow : HasDerivAt (fun x : ℝ => (1 - ((K : ℝ) + 1) * p + p * x) ^ (n - (C.halfDist + 1)))
      (((n - (C.halfDist + 1) : ℕ) : ℝ) *
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1) - 1) * p) v :=
    hlin.pow _
  have hlead := ha_pow.mul (cssMarginF0_hasDerivAt C P v)
  have hsum_deriv : ∀ ℓ : C.LogicalClass,
      ∃ dS : ℝ, HasDerivAt (fun x => ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p x) dS v ∧
        |dS| ≤ (2 ^ (n * (K + 1)) : ℝ) * (3 * (n : ℝ)) := by
    intro ℓ
    have hterm : ∀ Z ∈ subleadTrajs C P K ℓ,
        ∃ dZ : ℝ, HasDerivAt (fun x => subleadTerm C K Z p x) dZ v ∧ |dZ| ≤ 3 * (n : ℝ) := by
      intro Z _
      rcases hasDerivAt_monomial_bound (K := K) (n - trajWeight Z)
          (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card
          (roundSupp Z 0 ∩ roundSupp Z (Fin.last K)).card
          (p ^ (trajWeight Z - (C.halfDist + 2))) p v hp0 hpK hv0 hv1 with ⟨dZ, hdZ, hbdZ⟩
      refine ⟨dZ, hdZ, le_trans hbdZ ?_⟩
      have hc1 : |p ^ (trajWeight Z - (C.halfDist + 2))| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hp0 _)]; exact pow_le_one₀ hp0 hp1
      have hle1 : ((n - trajWeight Z : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n _
      have hle2 : ((symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_le_univ (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))))
      have hle3 : ((roundSupp Z 0 ∩ roundSupp Z (Fin.last K)).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_le_univ (roundSupp Z 0 ∩ roundSupp Z (Fin.last K)))
      calc |p ^ (trajWeight Z - (C.halfDist + 2))| *
            (((n - trajWeight Z : ℕ) : ℝ) +
              ((symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card : ℝ) +
              ((roundSupp Z 0 ∩ roundSupp Z (Fin.last K)).card : ℝ))
          ≤ 1 * ((n : ℝ) + (n : ℝ) + (n : ℝ)) :=
            mul_le_mul hc1 (by linarith) (by positivity) zero_le_one
        _ = 3 * (n : ℝ) := by ring
    choose dZ hdZ hbdZ using hterm
    have hdsum : HasDerivAt (fun x => ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p x)
        (∑ Z ∈ (subleadTrajs C P K ℓ).attach, dZ Z.1 Z.2) v := by
      have hfun : (fun x => ∑ Z ∈ subleadTrajs C P K ℓ, subleadTerm C K Z p x) =
          fun x => ∑ Z ∈ (subleadTrajs C P K ℓ).attach, subleadTerm C K Z.1 p x := by
        funext x; exact (Finset.sum_attach _ _).symm
      rw [hfun]
      exact HasDerivAt.fun_sum fun Z _ => hdZ Z.1 Z.2
    refine ⟨_, hdsum, ?_⟩
    calc |∑ Z ∈ (subleadTrajs C P K ℓ).attach, dZ Z.1 Z.2|
        ≤ ∑ Z ∈ (subleadTrajs C P K ℓ).attach, |dZ Z.1 Z.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Z ∈ (subleadTrajs C P K ℓ).attach, (3 * (n : ℝ)) :=
          Finset.sum_le_sum fun Z _ => hbdZ Z.1 Z.2
      _ = ((subleadTrajs C P K ℓ).card : ℝ) * (3 * (n : ℝ)) := by simp
      _ ≤ (2 ^ (n * (K + 1)) : ℝ) * (3 * (n : ℝ)) := by
          have hle : ((subleadTrajs C P K ℓ).card : ℝ) ≤ (2 ^ (n * (K + 1)) : ℝ) := by
            calc ((subleadTrajs C P K ℓ).card : ℝ)
                ≤ ((Finset.univ : Finset (Fin n → Fin (K + 1) → Bool)).card : ℝ) := by
                  exact_mod_cast Finset.card_le_univ _
              _ = (2 ^ (n * (K + 1)) : ℝ) := by
                  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                    Nat.cast_pow, Nat.cast_ofNat]
                  rw [← pow_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hle (by positivity)
  rcases hsum_deriv C.barLClass with ⟨d1, hd1, hb1⟩
  rcases hsum_deriv C.zeroClass with ⟨d0, hd0, hb0⟩
  have hRder : HasDerivAt (fun x => p * cssMarginRsub C P K p x) (p * (d1 - d0)) v :=
    (hd1.sub hd0).const_mul p
  have hFder : HasDerivAt (cssMarginF C P K p) _ v := hlead.add hRder
  refine ⟨_, hFder, ?_⟩
  have hsub_eq : (((n - (C.halfDist + 1) : ℕ) : ℝ) *
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1) - 1) * p * cssMarginF0 C P v +
      (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * cssMarginF0' C P v + p * (d1 - d0)) -
      (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * cssMarginF0' C P v =
      (((n - (C.halfDist + 1) : ℕ) : ℝ) *
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1) - 1) * cssMarginF0 C P v + (d1 - d0)) * p := by
    ring
  rw [hsub_eq, abs_mul, abs_of_nonneg hp0]
  refine mul_le_mul_of_nonneg_right ?_ hp0
  have hF0_abs : |cssMarginF0 C P v| ≤ N0 + N1 := by
    unfold cssMarginF0
    rw [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hv1) _)]
    have hlin_abs : |(N0 + N1) * v - N0| ≤ N0 + N1 := by
      rw [abs_le]; constructor <;> nlinarith
    calc (1 - v) ^ C.halfDist * |(N0 + N1) * v - N0|
        ≤ 1 * (N0 + N1) := mul_le_mul (pow_le_one₀ (sub_nonneg.mpr hv1) (by linarith))
          hlin_abs (abs_nonneg _) zero_le_one
      _ = N0 + N1 := one_mul _
  have hle_n : ((n - (C.halfDist + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n _
  have htermA : |((n - (C.halfDist + 1) : ℕ) : ℝ) *
      (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1) - 1) * cssMarginF0 C P v| ≤
      (n : ℝ) * (N0 + N1) := by
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg ha0 _)]
    calc ((n - (C.halfDist + 1) : ℕ) : ℝ) *
          (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1) - 1) * |cssMarginF0 C P v|
        ≤ (n : ℝ) * 1 * (N0 + N1) := by
          gcongr
          exact pow_le_one₀ ha0 ha1
      _ = (n : ℝ) * (N0 + N1) := by ring
  calc |((n - (C.halfDist + 1) : ℕ) : ℝ) *
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1) - 1) * cssMarginF0 C P v + (d1 - d0)|
      ≤ |((n - (C.halfDist + 1) : ℕ) : ℝ) *
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1) - 1) * cssMarginF0 C P v| + |d1 - d0| :=
          abs_add_le _ _
    _ ≤ (n : ℝ) * (N0 + N1) + (|d1| + |d0|) := by linarith [abs_sub d1 d0]
    _ ≤ (n : ℝ) * (N0 + N1) + 2 * (2 ^ (n * (K + 1)) : ℝ) * (3 * (n : ℝ)) := by linarith

/-- **Part 1 of Main Theorem 2**: Unique finite-rate crossing `v_burst(p) = v_* + O(p)` on any
compact `[ε, 1 - ε] ⊂ (0, 1)` containing `v_*` in its interior, with strict optimality of `0`
below `v_burst(p)` and `ℓ(Lbar)` above `v_burst(p)` over all `2^k` classes. -/
theorem css_universal_crossing {K : ℕ} (hK : 2 ≤ K) {ε : ℝ}
    (hε0 : 0 < ε) (hv_lo : ε < cssLimitingThreshold C P)
    (hv_hi : cssLimitingThreshold C P < 1 - ε) :
    ∃ C_rate : ℝ, 0 ≤ C_rate ∧ ∀ᶠ p in 𝓝[>] (0 : ℝ),
      ∃! v_burst ∈ Set.Icc ε (1 - ε),
        cssWitnessMass C P K p v_burst C.zeroClass = cssWitnessMass C P K p v_burst C.barLClass ∧
        |v_burst - cssLimitingThreshold C P| ≤ C_rate * p ∧
        (∀ v ∈ Set.Ico ε v_burst, ∀ ℓ ≠ C.zeroClass,
          cssWitnessMass C P K p v ℓ < cssWitnessMass C P K p v C.zeroClass) ∧
        (∀ v ∈ Set.Ioc v_burst (1 - ε), ∀ ℓ ≠ C.barLClass,
          cssWitnessMass C P K p v ℓ < cssWitnessMass C P K p v C.barLClass) ∧
        (∀ ℓ, ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
          cssWitnessMass C P K p v_burst ℓ < cssWitnessMass C P K p v_burst C.zeroClass) := by
  let N0 : ℝ := cssMult C P C.zeroClass
  let N1 : ℝ := cssMult C P C.barLClass
  let vStar : ℝ := cssLimitingThreshold C P
  have hN0 : 0 < N0 := by
    dsimp only [N0]
    exact_mod_cast (by have := cssMult_zero_pos C P; omega : 0 < cssMult C P C.zeroClass)
  have hN1 : 0 < N1 := by
    dsimp only [N1]
    exact_mod_cast (by have := cssMult_barL_pos C P; omega : 0 < cssMult C P C.barLClass)
  have hNsum : 0 < N0 + N1 := add_pos hN0 hN1
  have hvStar_eq : (N0 + N1) * vStar = N0 := by
    dsimp only [vStar, cssLimitingThreshold, N0, N1]
    exact mul_div_cancel₀ _ (ne_of_gt hNsum)
  have hvStar_mem : vStar ∈ Set.Ioo (0 : ℝ) 1 := cssLimitingThreshold_mem_Ioo C P
  have h1mvStar : 0 < 1 - vStar := sub_pos.mpr hvStar_mem.2
  let Bsub : ℝ := 2 * (2 ^ (n * (K + 1)) : ℝ)
  let Bder : ℝ := (n : ℝ) * (N0 + N1) + 2 * (2 ^ (n * (K + 1)) : ℝ) * (3 * (n : ℝ))
  let c0 : ℝ := ((1 - vStar) ^ C.halfDist * (N0 + N1)) / 2
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  have hF0'_at : cssMarginF0' C P vStar = (1 - vStar) ^ C.halfDist * (N0 + N1) := by
    unfold cssMarginF0'; dsimp only [N0, N1]; rw [hvStar_eq, sub_self, mul_zero, sub_zero]
  have hF0'_cont : Continuous (cssMarginF0' C P) := by unfold cssMarginF0'; fun_prop
  have hnhds : ∀ᶠ v in 𝓝 vStar, c0 ≤ cssMarginF0' C P v := by
    have ht := hF0'_cont.tendsto vStar
    rw [hF0'_at] at ht
    have hlt : c0 < (1 - vStar) ^ C.halfDist * (N0 + N1) := by
      dsimp only [c0]
      have hpos : 0 < (1 - vStar) ^ C.halfDist * (N0 + N1) := by positivity
      linarith
    exact ht.eventually (le_mem_nhds hlt)
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨δ0, hδ0_pos, hδ0⟩
  let δ : ℝ := min (δ0 / 2) (min ((vStar - ε) / 2) ((1 - ε - vStar) / 2))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_δ0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_lo : ε < vStar - δ := by
    have : δ ≤ (vStar - ε) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hhi_lt_1mε : vStar + δ < 1 - ε := by
    have : δ ≤ (1 - ε - vStar) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hF0'_ge_c0 : ∀ v ∈ Set.Icc (vStar - δ) (vStar + δ), c0 ≤ cssMarginF0' C P v := by
    intro v hv
    apply hδ0
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, hv.2]
  rcases cssWitnessMass_uniform_expansion C P hK with ⟨M, hMnn, hM⟩
  let C_rate : ℝ := 4 * Bsub / c0
  refine ⟨C_rate, by positivity, ?_⟩
  have hεm : 0 < ε ^ C.halfDist := pow_pos hε0 _
  have ha_half : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) ≤ (1 - ((K : ℝ) + 1) * p) ^ (n - (C.halfDist + 1)) := by
    have hc : Continuous (fun p : ℝ => (1 - ((K : ℝ) + 1) * p) ^ (n - (C.halfDist + 1))) := by
      fun_prop
    have ht : Tendsto (fun p : ℝ => (1 - ((K : ℝ) + 1) * p) ^ (n - (C.halfDist + 1)))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact ht.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  let p_cap : ℝ := min (1 / ((K : ℝ) + 1))
    (min (c0 / (4 * (Bder + 1)))
      (min (ε ^ C.halfDist * ((N0 + N1) * δ) / (4 * (Bsub + 1)))
        (min N0 N1 * (ε * ε ^ C.halfDist) / (4 * (M + 1)))))
  have hp_cap_pos : 0 < p_cap := by
    dsimp only [p_cap]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  filter_upwards [ha_half, Ioo_mem_nhdsGT hp_cap_pos] with p ha_h hp
  have hp0 : 0 < p := hp.1
  have hpK : ((K : ℝ) + 1) * p ≤ 1 := by
    have h1 : p < 1 / ((K : ℝ) + 1) := lt_of_lt_of_le hp.2 (min_le_left _ _)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp h1; linarith
  have hp_der : Bder * p < c0 / 4 := by
    have h1 : p < c0 / (4 * (Bder + 1)) :=
      lt_of_lt_of_le hp.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Bder + 1))).mp h1
    have h3 : Bder * p < (Bder + 1) * p := by linarith
    linarith
  have hp_band : Bsub * p < ε ^ C.halfDist * ((N0 + N1) * δ) / 2 := by
    have h1 : p < ε ^ C.halfDist * ((N0 + N1) * δ) / (4 * (Bsub + 1)) :=
      lt_of_lt_of_le hp.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Bsub + 1))).mp h1
    have h3 : Bsub * p < (Bsub + 1) * p := by linarith
    have h4 : 0 < ε ^ C.halfDist * ((N0 + N1) * δ) := by positivity
    linarith
  have hp_oth : 2 * M * p < min N0 N1 * (ε * ε ^ C.halfDist) := by
    have h1 : p < min N0 N1 * (ε * ε ^ C.halfDist) / (4 * (M + 1)) :=
      lt_of_lt_of_le hp.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))).mp h1
    have h3 : M * p < (M + 1) * p := by linarith
    have h4 : 0 < min N0 N1 * (ε * ε ^ C.halfDist) := by positivity
    linarith
  have ha_ge_half : ∀ v ∈ Set.Icc ε (1 - ε),
      (1 / 2 : ℝ) ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) := by
    intro v hv
    have hstep : 1 - ((K : ℝ) + 1) * p ≤ 1 - ((K : ℝ) + 1) * p + p * v := by
      have hmul : 0 ≤ p * v := mul_nonneg (le_of_lt hp0) (by linarith [hv.1])
      linarith
    exact le_trans ha_h (pow_le_pow_left₀ (by linarith) hstep _)
  have hF_neg_left : ∀ v ∈ Set.Icc ε (vStar - δ), cssMarginF C P K p v < 0 := by
    intro v hv
    have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1mv : ε ≤ 1 - v := by linarith [hv.2]
    have hlin : (N0 + N1) * v - N0 ≤ -((N0 + N1) * δ) := by
      have h1 : (N0 + N1) * v ≤ (N0 + N1) * (vStar - δ) :=
        mul_le_mul_of_nonneg_left hv.2 (le_of_lt hNsum)
      linarith
    have hF0_neg : cssMarginF0 C P v ≤ -(ε ^ C.halfDist * ((N0 + N1) * δ)) := by
      unfold cssMarginF0
      have hpow : ε ^ C.halfDist ≤ (1 - v) ^ C.halfDist := pow_le_pow_left₀ (le_of_lt hε0) h1mv _
      have h1 : ε ^ C.halfDist * ((N0 + N1) * δ) ≤ (1 - v) ^ C.halfDist * (-((N0 + N1) * v - N0)) :=
        mul_le_mul hpow (by linarith) (by positivity) (pow_nonneg (by linarith) _)
      dsimp only [N0, N1] at h1; linarith
    have ha_v := ha_ge_half v ⟨hv.1, by linarith [hv.2]⟩
    have hR := (abs_le.mp (cssMarginRsub_abs C P (le_of_lt hp0) hpK hv01.1 hv01.2)).2
    have hprod : (1 / 2 : ℝ) * (ε ^ C.halfDist * ((N0 + N1) * δ)) ≤
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * (-cssMarginF0 C P v) :=
      mul_le_mul ha_v (by linarith) (by positivity) (by linarith)
    have hpR : p * cssMarginRsub C P K p v ≤ p * Bsub :=
      mul_le_mul_of_nonneg_left hR (le_of_lt hp0)
    unfold cssMarginF; linarith
  have hF_pos_right : ∀ v ∈ Set.Icc (vStar + δ) (1 - ε), 0 < cssMarginF C P K p v := by
    intro v hv
    have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1mv : ε ≤ 1 - v := by linarith [hv.2]
    have hlin : (N0 + N1) * δ ≤ (N0 + N1) * v - N0 := by
      have h1 : (N0 + N1) * (vStar + δ) ≤ (N0 + N1) * v :=
        mul_le_mul_of_nonneg_left hv.1 (le_of_lt hNsum)
      linarith
    have hF0_pos : ε ^ C.halfDist * ((N0 + N1) * δ) ≤ cssMarginF0 C P v := by
      unfold cssMarginF0
      have hpow : ε ^ C.halfDist ≤ (1 - v) ^ C.halfDist := pow_le_pow_left₀ (le_of_lt hε0) h1mv _
      exact mul_le_mul hpow hlin (by positivity) (pow_nonneg (by linarith) _)
    have ha_v := ha_ge_half v ⟨by linarith [hv.1], hv.2⟩
    have hR := (abs_le.mp (cssMarginRsub_abs C P (le_of_lt hp0) hpK hv01.1 hv01.2)).1
    have hprod : (1 / 2 : ℝ) * (ε ^ C.halfDist * ((N0 + N1) * δ)) ≤
        (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * cssMarginF0 C P v :=
      mul_le_mul ha_v hF0_pos (by positivity) (by linarith)
    have hpR : -(p * Bsub) ≤ p * cssMarginRsub C P K p v := by
      have := mul_le_mul_of_nonneg_left hR (le_of_lt hp0); linarith
    unfold cssMarginF; linarith
  have hF_deriv_pos : ∀ v ∈ Set.Icc (vStar - δ) (vStar + δ),
      ∃ dF : ℝ, HasDerivAt (cssMarginF C P K p) dF v ∧ c0 / 4 ≤ dF := by
    intro v hv
    have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rcases cssMarginF_deriv_bound C P (le_of_lt hp0) hpK hv01.1 hv01.2 with ⟨dF, hdF, hbd⟩
    have ha_v := ha_ge_half v ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hF0'_v := hF0'_ge_c0 v hv
    have hprod : c0 / 2 ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * cssMarginF0' C P v := by
      calc c0 / 2 = (1 / 2) * c0 := by ring
        _ ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - (C.halfDist + 1)) * cssMarginF0' C P v :=
          mul_le_mul ha_v hF0'_v (le_of_lt hc0_pos) (by linarith)
    have hlow := (abs_le.mp hbd).1
    exact ⟨dF, hdF, by linarith⟩
  have hF_mvt : ∀ u w : ℝ, u ∈ Set.Icc (vStar - δ) (vStar + δ) →
      w ∈ Set.Icc (vStar - δ) (vStar + δ) → u < w →
      (c0 / 4) * (w - u) ≤ cssMarginF C P K p w - cssMarginF C P K p u := by
    intro u w hu hw huw
    have hcont : ContinuousOn (cssMarginF C P K p) (Set.Icc u w) := fun x hx =>
      let ⟨_, hd, _⟩ := hF_deriv_pos x ⟨le_trans hu.1 hx.1, le_trans hx.2 hw.2⟩
      hd.continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo u w, DifferentiableAt ℝ (cssMarginF C P K p) x := fun x hx =>
      let ⟨_, hd, _⟩ := hF_deriv_pos x ⟨le_trans hu.1 (le_of_lt hx.1), le_trans (le_of_lt hx.2) hw.2⟩
      hd.differentiableAt
    rcases exists_deriv_eq_slope (cssMarginF C P K p) huw hcont
        (fun x hx => (hdiff x hx).differentiableWithinAt) with ⟨ξ, hξ, hslope⟩
    rcases hF_deriv_pos ξ ⟨le_trans hu.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hw.2⟩ with
      ⟨dF, hdF, hd_ge⟩
    rw [hdF.deriv] at hslope
    have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt huw))).mp hslope
    have hge := mul_le_mul_of_nonneg_right hd_ge (sub_nonneg.mpr (le_of_lt huw))
    linarith
  have hcont_band : ContinuousOn (cssMarginF C P K p) (Set.Icc (vStar - δ) (vStar + δ)) := fun x hx =>
    let ⟨_, hd, _⟩ := hF_deriv_pos x hx
    hd.continuousAt.continuousWithinAt
  have hF_lo_neg := hF_neg_left (vStar - δ) ⟨le_of_lt hε_lt_lo, le_rfl⟩
  have hF_hi_pos := hF_pos_right (vStar + δ) ⟨le_rfl, le_of_lt hhi_lt_1mε⟩
  rcases intermediate_value_Icc (by linarith : vStar - δ ≤ vStar + δ) hcont_band
      ⟨le_of_lt hF_lo_neg, le_of_lt hF_hi_pos⟩ with ⟨v_burst, hvb_band, hvb_zero⟩
  have hvb_mem : v_burst ∈ Set.Icc ε (1 - ε) :=
    ⟨by linarith [hvb_band.1], by linarith [hvb_band.2]⟩
  have hF_neg_below : ∀ v ∈ Set.Ico ε v_burst, cssMarginF C P K p v < 0 := by
    intro v hv
    by_cases hleft : v ≤ vStar - δ
    · exact hF_neg_left v ⟨hv.1, hleft⟩
    · have hmvt := hF_mvt v v_burst ⟨by linarith, by linarith [hv.2, hvb_band.2]⟩ hvb_band hv.2
      have hpos : 0 < (c0 / 4) * (v_burst - v) := mul_pos (by linarith) (sub_pos.mpr hv.2)
      linarith
  have hF_pos_above : ∀ v ∈ Set.Ioc v_burst (1 - ε), 0 < cssMarginF C P K p v := by
    intro v hv
    by_cases hright : vStar + δ ≤ v
    · exact hF_pos_right v ⟨hright, hv.2⟩
    · have hmvt := hF_mvt v_burst v hvb_band ⟨by linarith [hv.1, hvb_band.1], by linarith⟩ hv.1
      have hpos : 0 < (c0 / 4) * (v - v_burst) := mul_pos (by linarith) (sub_pos.mpr hv.1)
      linarith
  have hvb_rate : |v_burst - vStar| ≤ C_rate * p := by
    have hF_at_vStar : |cssMarginF C P K p vStar| ≤ Bsub * p := by
      have hF0_0 : cssMarginF0 C P vStar = 0 := by
        unfold cssMarginF0
        have h' : ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * vStar =
            (cssMult C P C.zeroClass : ℝ) := hvStar_eq
        rw [h', sub_self, mul_zero]
      unfold cssMarginF
      rw [hF0_0, mul_zero, zero_add, abs_mul, abs_of_nonneg (le_of_lt hp0)]
      have hR := cssMarginRsub_abs C P (le_of_lt hp0) hpK (le_of_lt hvStar_mem.1) (le_of_lt hvStar_mem.2)
      have hmul := mul_le_mul_of_nonneg_left hR (le_of_lt hp0)
      linarith
    have hmvt_abs : (c0 / 4) * |v_burst - vStar| ≤ |cssMarginF C P K p vStar| := by
      rcases lt_trichotomy v_burst vStar with hlt | heq | hgt
      · have hm := hF_mvt v_burst vStar hvb_band ⟨by linarith, by linarith⟩ hlt
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        calc (c0 / 4) * (vStar - v_burst) ≤ cssMarginF C P K p vStar - cssMarginF C P K p v_burst := hm
          _ = cssMarginF C P K p vStar := by rw [hvb_zero, sub_zero]
          _ ≤ |cssMarginF C P K p vStar| := le_abs_self _
      · rw [heq, sub_self, abs_zero, mul_zero]; exact abs_nonneg _
      · have hm := hF_mvt vStar v_burst ⟨by linarith, by linarith⟩ hvb_band hgt
        rw [abs_of_pos (sub_pos.mpr hgt)]
        calc (c0 / 4) * (v_burst - vStar) ≤ cssMarginF C P K p v_burst - cssMarginF C P K p vStar := hm
          _ = -cssMarginF C P K p vStar := by rw [hvb_zero, zero_sub]
          _ ≤ |cssMarginF C P K p vStar| := neg_le_abs _
    dsimp only [C_rate]
    have h1 : (c0 / 4) * |v_burst - vStar| ≤ Bsub * p := le_trans hmvt_abs hF_at_vStar
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0_pos]
    linarith
  have hoth_lt : ∀ v ∈ Set.Icc ε (1 - ε), ∀ ℓ : C.LogicalClass,
      ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
      cssWitnessMass C P K p v ℓ < cssWitnessMass C P K p v C.zeroClass ∧
      cssWitnessMass C P K p v ℓ < cssWitnessMass C P K p v C.barLClass := by
    intro v hv ℓ hℓ0 hℓL
    have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hexp := hM p v (le_of_lt hp0) hpK hv01.1 hv01.2
    have hWℓ := (hexp.2.2 ℓ hℓ0 hℓL).2
    have hW0_lo := (abs_le.mp hexp.1).1
    have hWL_lo := (abs_le.mp hexp.2.1).1
    have h1mv : ε ≤ 1 - v := by linarith [hv.2]
    have hpow_ge : ε * ε ^ C.halfDist ≤ (1 - v) ^ (C.halfDist + 1) := by
      rw [pow_succ']
      exact mul_le_mul h1mv (pow_le_pow_left₀ (le_of_lt hε0) h1mv _) (pow_nonneg (le_of_lt hε0) _) (by linarith)
    have hvpow_ge : ε * ε ^ C.halfDist ≤ v * (1 - v) ^ C.halfDist :=
      mul_le_mul hv.1 (pow_le_pow_left₀ (le_of_lt hε0) h1mv _) (pow_nonneg (le_of_lt hε0) _) (by linarith [hv.1])
    have hp_pos_m1 : 0 < p ^ (C.halfDist + 1) := pow_pos hp0 _
    have hp_eq : p ^ (C.halfDist + 2) = p ^ (C.halfDist + 1) * p := pow_succ _ _
    constructor
    · have hlead0 : min N0 N1 * (ε * ε ^ C.halfDist) ≤ N0 * (1 - v) ^ (C.halfDist + 1) :=
        mul_le_mul (min_le_left _ _) hpow_ge (by positivity) (le_of_lt hN0)
      have hstep : 2 * M * p ^ (C.halfDist + 2) <
          N0 * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) := by
        rw [hp_eq]
        have h1 : 2 * M * p < N0 * (1 - v) ^ (C.halfDist + 1) := lt_of_lt_of_le hp_oth hlead0
        calc 2 * M * (p ^ (C.halfDist + 1) * p) = p ^ (C.halfDist + 1) * (2 * M * p) := by ring
          _ < p ^ (C.halfDist + 1) * (N0 * (1 - v) ^ (C.halfDist + 1)) :=
              mul_lt_mul_of_pos_left h1 hp_pos_m1
          _ = N0 * p ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) := by ring
      linarith
    · have hleadL : min N0 N1 * (ε * ε ^ C.halfDist) ≤ N1 * (v * (1 - v) ^ C.halfDist) :=
        mul_le_mul (min_le_right _ _) hvpow_ge (by positivity) (le_of_lt hN1)
      have hstep : 2 * M * p ^ (C.halfDist + 2) <
          N1 * p ^ (C.halfDist + 1) * v * (1 - v) ^ C.halfDist := by
        rw [hp_eq]
        have h1 : 2 * M * p < N1 * (v * (1 - v) ^ C.halfDist) := lt_of_lt_of_le hp_oth hleadL
        calc 2 * M * (p ^ (C.halfDist + 1) * p) = p ^ (C.halfDist + 1) * (2 * M * p) := by ring
          _ < p ^ (C.halfDist + 1) * (N1 * (v * (1 - v) ^ C.halfDist)) :=
              mul_lt_mul_of_pos_left h1 hp_pos_m1
          _ = N1 * p ^ (C.halfDist + 1) * v * (1 - v) ^ C.halfDist := by ring
      linarith
  refine ⟨v_burst, ⟨hvb_mem, ?_, hvb_rate, ?_, ?_, ?_⟩, ?_⟩
  · have := cssMarginF_eq C P hK p v_burst; rw [hvb_zero, mul_zero] at this; linarith
  · intro v hv ℓ hℓ0
    by_cases hℓL : ℓ = C.barLClass
    · subst hℓL
      have hneg := hF_neg_below v hv
      have heq := cssMarginF_eq C P hK p v
      have hmul : p ^ (C.halfDist + 1) * cssMarginF C P K p v < 0 :=
        mul_neg_of_pos_of_neg (pow_pos hp0 _) hneg
      linarith
    · exact (hoth_lt v ⟨hv.1, by linarith [hv.2, hvb_mem.2]⟩ ℓ hℓ0 hℓL).1
  · intro v hv ℓ hℓL
    by_cases hℓ0 : ℓ = C.zeroClass
    · subst hℓ0
      have hpos := hF_pos_above v hv
      have heq := cssMarginF_eq C P hK p v
      have hmul : 0 < p ^ (C.halfDist + 1) * cssMarginF C P K p v := mul_pos (pow_pos hp0 _) hpos
      linarith
    · exact (hoth_lt v ⟨by linarith [hv.1, hvb_mem.1], hv.2⟩ ℓ hℓ0 hℓL).2
  · intro ℓ hℓ0 hℓL
    exact (hoth_lt v_burst hvb_mem ℓ hℓ0 hℓL).1
  · intro v' ⟨hv'_mem, hv'_eq, _⟩
    have hF0' : cssMarginF C P K p v' = 0 := by
      have := cssMarginF_eq C P hK p v'
      have h0 : p ^ (C.halfDist + 1) * cssMarginF C P K p v' = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt (pow_pos hp0 _))
    rcases lt_trichotomy v' v_burst with hlt | heq | hgt
    · exfalso; linarith [hF_neg_below v' ⟨hv'_mem.1, hlt⟩]
    · exact heq
    · exfalso; linarith [hF_pos_above v' ⟨hgt, hv'_mem.2⟩]

/-- **Part 2 of Main Theorem 2**: Horizon-indistinguishable endpoint separation (`v_A = p` vs any
fixed `v_B ∈ (v_*, 1)`), stated directly for genuine stationary renewal `WaitingTimeLaw`s
`lawA` and `lawB` (both their `K`-round `n`-qubit fault/syndrome distributions and their `(K + 1)`-round
logical-coset witness masses `cssWitnessMassOfLaw`). -/
theorem css_universal_endpoint_separation {K : ℕ} (hK : 2 ≤ K)
    {vB : ℝ} (hvB_lo : cssLimitingThreshold C P < vB) (hvB_hi : vB < 1) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ),
      ∃ (lawA lawB : WaitingTimeLaw),
        lawA.rate = p ∧ lawB.rate = p ∧
        (∀ k, 1 ≤ k → k < K → returnProb lawA.pmf k = 0 ∧ returnProb lawB.pmf k = 0) ∧
        returnProb lawA.pmf K = p ∧ returnProb lawB.pmf K = vB ∧
        (∀ Z : Fin n → Fin K → Bool,
          multiWordProb lawA.rate (returnProb lawA.pmf) Z =
          multiWordProb lawB.rate (returnProb lawB.pmf) Z) ∧
        (∀ y : Fin K → Fin r → Bool,
          cssSyndromeDistOfLaw C lawA y = cssSyndromeDistOfLaw C lawB y) ∧
        (∀ ℓ ≠ C.zeroClass,
          cssWitnessMassOfLaw C P K lawA ℓ < cssWitnessMassOfLaw C P K lawA C.zeroClass) ∧
        (∀ ℓ ≠ C.barLClass,
          cssWitnessMassOfLaw C P K lawB ℓ < cssWitnessMassOfLaw C P K lawB C.barLClass) := by
  let N0 : ℝ := cssMult C P C.zeroClass
  let N1 : ℝ := cssMult C P C.barLClass
  let vStar : ℝ := cssLimitingThreshold C P
  have hN0 : 0 < N0 := by
    dsimp only [N0]
    exact_mod_cast (by have := cssMult_zero_pos C P; omega : 0 < cssMult C P C.zeroClass)
  have hN1 : 0 < N1 := by
    dsimp only [N1]
    exact_mod_cast (by have := cssMult_barL_pos C P; omega : 0 < cssMult C P C.barLClass)
  have hNsum : 0 < N0 + N1 := add_pos hN0 hN1
  have hvStar_eq : (N0 + N1) * vStar = N0 := by
    dsimp only [vStar, cssLimitingThreshold, N0, N1]
    exact mul_div_cancel₀ _ (ne_of_gt hNsum)
  have hvStar_mem : vStar ∈ Set.Ioo (0 : ℝ) 1 := cssLimitingThreshold_mem_Ioo C P
  have hvB_pos : 0 < vB := lt_trans hvStar_mem.1 hvB_lo
  have h1mvB : 0 < 1 - vB := sub_pos.mpr hvB_hi
  have hF0_B_pos : 0 < cssMarginF0 C P vB := by
    unfold cssMarginF0
    have hlin : 0 < (N0 + N1) * vB - N0 := by
      have h1 : (N0 + N1) * vStar < (N0 + N1) * vB := mul_lt_mul_of_pos_left hvB_lo hNsum
      linarith
    exact mul_pos (pow_pos h1mvB _) hlin
  rcases cssWitnessMass_uniform_expansion C P hK with ⟨M, hMnn, hM⟩
  have h1mp_ge : ∀ᶠ p in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ (1 - p) ^ (C.halfDist + 1) := by
    have hc : Continuous (fun p : ℝ => (1 - p) ^ (C.halfDist + 1)) := by fun_prop
    have ht : Tendsto (fun p : ℝ => (1 - p) ^ (C.halfDist + 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact ht.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  let p_cap2 : ℝ := min (1 / ((K : ℝ) + 1))
    (min (N0 / (4 * (N1 + 2 * M + 1)))
      (min (cssMarginF0 C P vB / (4 * (M + 1))) (N1 * vB * (1 - vB) ^ C.halfDist / (4 * (M + 1)))))
  have hp_cap2_pos : 0 < p_cap2 := by
    dsimp only [p_cap2]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  filter_upwards [h1mp_ge, Ioo_mem_nhdsGT hp_cap2_pos] with p h1mp hp
  have hp0 : 0 < p := hp.1
  have hpK_lt : p < 1 / ((K : ℝ) + 1) := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpK : ((K : ℝ) + 1) * p ≤ 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hpK_lt; linarith
  have hp1 : p < 1 := by
    have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
    have h1 : p < ((K : ℝ) + 1) * p := by simpa using mul_lt_mul_of_pos_right hK1 hp0
    linarith
  have hpA_bound : (N1 + 2 * M) * p < N0 / 2 := by
    have h1 : p < N0 / (4 * (N1 + 2 * M + 1)) :=
      lt_of_lt_of_le hp.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (N1 + 2 * M + 1))).mp h1
    have h3 : (N1 + 2 * M) * p < (N1 + 2 * M + 1) * p := by linarith
    linarith
  have hpB_margin : 2 * M * p < cssMarginF0 C P vB := by
    have h1 : p < cssMarginF0 C P vB / (4 * (M + 1)) :=
      lt_of_lt_of_le hp.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))).mp h1
    have h3 : M * p < (M + 1) * p := by linarith
    linarith
  have hpB_oth : 2 * M * p < N1 * vB * (1 - vB) ^ C.halfDist := by
    have h1 : p < N1 * vB * (1 - vB) ^ C.halfDist / (4 * (M + 1)) :=
      lt_of_lt_of_le hp.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))).mp h1
    have h3 : M * p < (M + 1) * p := by linarith
    have h4 : 0 < N1 * vB * (1 - vB) ^ C.halfDist := by positivity
    linarith
  let lawA := deadTimeWaitingLaw hK hp0 hpK_lt (le_of_lt hp0) hp1
  let lawB := deadTimeWaitingLaw hK hp0 hpK_lt (le_of_lt hvB_pos) hvB_hi
  have hrA := deadTimeWaitingLaw_rate hK hp0 hpK_lt (le_of_lt hp0) hp1
  have hrB := deadTimeWaitingLaw_rate hK hp0 hpK_lt (le_of_lt hvB_pos) hvB_hi
  have hretA := deadTimeWaitingLaw_returnProb hK hp0 hpK_lt (le_of_lt hp0) hp1
  have hretB := deadTimeWaitingLaw_returnProb hK hp0 hpK_lt (le_of_lt hvB_pos) hvB_hi
  have hmassA : ∀ ℓ, cssWitnessMassOfLaw C P K lawA ℓ = cssWitnessMass C P K p p ℓ :=
    fun ℓ => cssWitnessMassOfLaw_deadTime C P hK lawA hrA hretA.1 hretA.2 ℓ
  have hmassB : ∀ ℓ, cssWitnessMassOfLaw C P K lawB ℓ = cssWitnessMass C P K p vB ℓ :=
    fun ℓ => cssWitnessMassOfLaw_deadTime C P hK lawB hrB hretB.1 hretB.2 ℓ
  refine ⟨lawA, lawB, hrA, hrB, fun k hk1 hkK => ⟨hretA.1 k hk1 hkK, hretB.1 k hk1 hkK⟩,
    hretA.2, hretB.2, ?_, ?_, ?_, ?_⟩
  · intro Z
    rw [hrA, hrB]
    exact multiWordProb_deadTime_horizon_eq p hretA.1 hretB.1 Z
  · intro y
    exact cssSyndromeDistOfLaw_deadTime_horizon_eq C lawA lawB hrA hrB hretA.1 hretB.1 y
  · intro ℓ hℓ0
    rw [hmassA ℓ, hmassA C.zeroClass]
    have hexp := hM p p (le_of_lt hp0) hpK (le_of_lt hp0) (le_of_lt hp1)
    have hW0_lo := (abs_le.mp hexp.1).1
    have hp_pos_m1 : 0 < p ^ (C.halfDist + 1) := pow_pos hp0 _
    have hp_eq : p ^ (C.halfDist + 2) = p ^ (C.halfDist + 1) * p := pow_succ _ _
    have hN0_half : N0 / 2 ≤ N0 * (1 - p) ^ (C.halfDist + 1) := by
      have := mul_le_mul_of_nonneg_left h1mp (le_of_lt hN0); linarith
    by_cases hℓL : ℓ = C.barLClass
    · subst hℓL
      have hWL_hi := (abs_le.mp hexp.2.1).2
      have h1mp_le1 : (1 - p) ^ C.halfDist ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hgap : N1 * p ^ (C.halfDist + 1) * p * (1 - p) ^ C.halfDist +
          2 * M * p ^ (C.halfDist + 2) <
          N0 * p ^ (C.halfDist + 1) * (1 - p) ^ (C.halfDist + 1) := by
        calc N1 * p ^ (C.halfDist + 1) * p * (1 - p) ^ C.halfDist + 2 * M * p ^ (C.halfDist + 2)
            ≤ N1 * p ^ (C.halfDist + 1) * p * 1 + 2 * M * (p ^ (C.halfDist + 1) * p) := by
              rw [hp_eq]
              have := mul_le_mul_of_nonneg_left h1mp_le1
                (show 0 ≤ N1 * p ^ (C.halfDist + 1) * p by positivity)
              linarith
          _ = p ^ (C.halfDist + 1) * ((N1 + 2 * M) * p) := by ring
          _ < p ^ (C.halfDist + 1) * (N0 / 2) := mul_lt_mul_of_pos_left hpA_bound hp_pos_m1
          _ ≤ p ^ (C.halfDist + 1) * (N0 * (1 - p) ^ (C.halfDist + 1)) :=
              mul_le_mul_of_nonneg_left hN0_half (le_of_lt hp_pos_m1)
          _ = N0 * p ^ (C.halfDist + 1) * (1 - p) ^ (C.halfDist + 1) := by ring
      linarith
    · have hWℓ := (hexp.2.2 ℓ hℓ0 hℓL).2
      have hgap : 2 * M * p ^ (C.halfDist + 2) <
          N0 * p ^ (C.halfDist + 1) * (1 - p) ^ (C.halfDist + 1) := by
        rw [hp_eq]
        have h1 : 2 * M * p < N0 / 2 := by
          have hN1p : 0 < N1 * p := mul_pos hN1 hp0
          linarith
        calc 2 * M * (p ^ (C.halfDist + 1) * p) = p ^ (C.halfDist + 1) * (2 * M * p) := by ring
          _ < p ^ (C.halfDist + 1) * (N0 / 2) := mul_lt_mul_of_pos_left h1 hp_pos_m1
          _ ≤ p ^ (C.halfDist + 1) * (N0 * (1 - p) ^ (C.halfDist + 1)) :=
              mul_le_mul_of_nonneg_left hN0_half (le_of_lt hp_pos_m1)
          _ = N0 * p ^ (C.halfDist + 1) * (1 - p) ^ (C.halfDist + 1) := by ring
      linarith
  · intro ℓ hℓL
    rw [hmassB ℓ, hmassB C.barLClass]
    have hexp := hM p vB (le_of_lt hp0) hpK (le_of_lt hvB_pos) (le_of_lt hvB_hi)
    have hWL_lo := (abs_le.mp hexp.2.1).1
    have hp_pos_m1 : 0 < p ^ (C.halfDist + 1) := pow_pos hp0 _
    have hp_eq : p ^ (C.halfDist + 2) = p ^ (C.halfDist + 1) * p := pow_succ _ _
    by_cases hℓ0 : ℓ = C.zeroClass
    · subst hℓ0
      have hW0_hi := (abs_le.mp hexp.1).2
      have hdiff_id : N1 * p ^ (C.halfDist + 1) * vB * (1 - vB) ^ C.halfDist -
          N0 * p ^ (C.halfDist + 1) * (1 - vB) ^ (C.halfDist + 1) =
          p ^ (C.halfDist + 1) * cssMarginF0 C P vB := by
        unfold cssMarginF0; dsimp only [N0, N1]; rw [pow_succ]; ring
      have hgap : 2 * M * p ^ (C.halfDist + 2) < p ^ (C.halfDist + 1) * cssMarginF0 C P vB := by
        rw [hp_eq]
        calc 2 * M * (p ^ (C.halfDist + 1) * p) = p ^ (C.halfDist + 1) * (2 * M * p) := by ring
          _ < p ^ (C.halfDist + 1) * cssMarginF0 C P vB := mul_lt_mul_of_pos_left hpB_margin hp_pos_m1
      linarith
    · have hWℓ := (hexp.2.2 ℓ hℓ0 hℓL).2
      have hgap : 2 * M * p ^ (C.halfDist + 2) <
          N1 * p ^ (C.halfDist + 1) * vB * (1 - vB) ^ C.halfDist := by
        rw [hp_eq]
        calc 2 * M * (p ^ (C.halfDist + 1) * p) = p ^ (C.halfDist + 1) * (2 * M * p) := by ring
          _ < p ^ (C.halfDist + 1) * (N1 * vB * (1 - vB) ^ C.halfDist) :=
              mul_lt_mul_of_pos_left hpB_oth hp_pos_m1
          _ = N1 * p ^ (C.halfDist + 1) * vB * (1 - vB) ^ C.halfDist := by ring
      linarith

/-- **Arbitrary compact interval & explicit Main Eq. (3) limit (`Tendsto`) over genuine
`WaitingTimeLaw`s**: on any compact `[a, b] ⊂ (0, 1)` containing `v_*` in its interior, there is a
finite-rate crossing function `v_burst(p) → v_*` as `p → 0⁺` such that for sufficiently small `p`,
every `v ∈ [a, b]` is realized by a genuine dead-time `WaitingTimeLaw` with identical `K`-round
`n`-qubit fault/syndrome distributions, and `v_burst(p) ∈ (a, b)` is the unique reversal point on
`[a, b]` across all `2^k` logical cosets. -/
theorem css_universal_crossing_compact {K : ℕ} (hK : 2 ≤ K) {a b : ℝ}
    (ha0 : 0 < a) (hav : a < cssLimitingThreshold C P)
    (hvb : cssLimitingThreshold C P < b) (hb1 : b < 1) :
    ∃ v_burst : ℝ → ℝ,
      Tendsto v_burst (𝓝[>] (0 : ℝ)) (𝓝 (cssLimitingThreshold C P)) ∧
      ∀ᶠ p in 𝓝[>] (0 : ℝ),
        (∃ hp0 : 0 < p, ∃ hpK : p < 1 / ((K : ℝ) + 1),
          (∀ v₁ v₂ : ℝ, ∀ hv1 : v₁ ∈ Set.Icc a b, ∀ hv2 : v₂ ∈ Set.Icc a b,
            let W₁ := deadTimeWaitingLaw hK hp0 hpK (le_trans (le_of_lt ha0) hv1.1) (lt_of_le_of_lt hv1.2 hb1)
            let W₂ := deadTimeWaitingLaw hK hp0 hpK (le_trans (le_of_lt ha0) hv2.1) (lt_of_le_of_lt hv2.2 hb1)
            (∀ Z : Fin n → Fin K → Bool,
              multiWordProb W₁.rate (returnProb W₁.pmf) Z =
              multiWordProb W₂.rate (returnProb W₂.pmf) Z) ∧
            (∀ y : Fin K → Fin r → Bool,
              cssSyndromeDistOfLaw C W₁ y = cssSyndromeDistOfLaw C W₂ y)) ∧
          v_burst p ∈ Set.Ioo a b ∧
          (∀ (v : ℝ) (hv : v ∈ Set.Icc a b),
            let W := deadTimeWaitingLaw hK hp0 hpK (le_trans (le_of_lt ha0) hv.1)
              (lt_of_le_of_lt hv.2 hb1)
            (v = v_burst p ↔
              cssWitnessMassOfLaw C P K W C.zeroClass = cssWitnessMassOfLaw C P K W C.barLClass) ∧
            (v < v_burst p → ∀ ℓ ≠ C.zeroClass,
              cssWitnessMassOfLaw C P K W ℓ < cssWitnessMassOfLaw C P K W C.zeroClass) ∧
            (v_burst p < v → ∀ ℓ ≠ C.barLClass,
              cssWitnessMassOfLaw C P K W ℓ < cssWitnessMassOfLaw C P K W C.barLClass) ∧
            (v = v_burst p → ∀ ℓ, ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
              cssWitnessMassOfLaw C P K W ℓ < cssWitnessMassOfLaw C P K W C.zeroClass))) := by
  classical
  let ε : ℝ := min a (1 - b)
  have hε0 : 0 < ε := lt_min ha0 (sub_pos.mpr hb1)
  have hε_le_a : ε ≤ a := min_le_left _ _
  have hb_le_1mε : b ≤ 1 - ε := by
    have : ε ≤ 1 - b := min_le_right _ _
    linarith
  have hv_lo : ε < cssLimitingThreshold C P := lt_of_le_of_lt hε_le_a hav
  have hv_hi : cssLimitingThreshold C P < 1 - ε := lt_of_lt_of_le hvb hb_le_1mε
  rcases css_universal_crossing C P hK hε0 hv_lo hv_hi with ⟨C_rate, hCnn, hev⟩
  let P_good : ℝ → Prop := fun p =>
    ∃! v_burst ∈ Set.Icc ε (1 - ε),
      cssWitnessMass C P K p v_burst C.zeroClass = cssWitnessMass C P K p v_burst C.barLClass ∧
      |v_burst - cssLimitingThreshold C P| ≤ C_rate * p ∧
      (∀ v ∈ Set.Ico ε v_burst, ∀ ℓ ≠ C.zeroClass,
        cssWitnessMass C P K p v ℓ < cssWitnessMass C P K p v C.zeroClass) ∧
      (∀ v ∈ Set.Ioc v_burst (1 - ε), ∀ ℓ ≠ C.barLClass,
        cssWitnessMass C P K p v ℓ < cssWitnessMass C P K p v C.barLClass) ∧
      (∀ ℓ, ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
        cssWitnessMass C P K p v_burst ℓ < cssWitnessMass C P K p v_burst C.zeroClass)
  let v_burst : ℝ → ℝ := fun p =>
    if h : P_good p then h.exists.choose else cssLimitingThreshold C P
  have hlim : Tendsto v_burst (𝓝[>] (0 : ℝ)) (𝓝 (cssLimitingThreshold C P)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hsmall : ∀ᶠ p in 𝓝[>] (0 : ℝ), C_rate * p < δ := by
      have hc : Continuous (fun p : ℝ => C_rate * p) := continuous_const.mul continuous_id
      have ht : Tendsto (fun p : ℝ => C_rate * p) (𝓝[>] 0) (𝓝 0) := by
        simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      exact ht.eventually (gt_mem_nhds hδ)
    filter_upwards [hev, hsmall] with p hp hCp
    rw [Real.dist_eq]
    dsimp only [v_burst]
    rw [dif_pos hp]
    exact lt_of_le_of_lt hp.exists.choose_spec.2.2.1 hCp
  refine ⟨v_burst, hlim, ?_⟩
  let gap : ℝ := min (cssLimitingThreshold C P - a) (b - cssLimitingThreshold C P)
  have hgap_pos : 0 < gap := lt_min (sub_pos.mpr hav) (sub_pos.mpr hvb)
  have hsmall_gap : ∀ᶠ p in 𝓝[>] (0 : ℝ), C_rate * p < gap := by
    have hc : Continuous (fun p : ℝ => C_rate * p) := continuous_const.mul continuous_id
    have ht : Tendsto (fun p : ℝ => C_rate * p) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact ht.eventually (gt_mem_nhds hgap_pos)
  filter_upwards [hev, hsmall_gap,
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))] with p hp hCp hpIoo
  refine ⟨hpIoo.1, hpIoo.2, ?_, ?_, ?_⟩
  · intro v₁ v₂ hv1 hv2
    have hr1 := deadTimeWaitingLaw_rate hK hpIoo.1 hpIoo.2
      (le_trans (le_of_lt ha0) hv1.1) (lt_of_le_of_lt hv1.2 hb1)
    have hr2 := deadTimeWaitingLaw_rate hK hpIoo.1 hpIoo.2
      (le_trans (le_of_lt ha0) hv2.1) (lt_of_le_of_lt hv2.2 hb1)
    have hret1 := deadTimeWaitingLaw_returnProb hK hpIoo.1 hpIoo.2
      (le_trans (le_of_lt ha0) hv1.1) (lt_of_le_of_lt hv1.2 hb1)
    have hret2 := deadTimeWaitingLaw_returnProb hK hpIoo.1 hpIoo.2
      (le_trans (le_of_lt ha0) hv2.1) (lt_of_le_of_lt hv2.2 hb1)
    refine ⟨fun Z => ?_, fun y =>
      cssSyndromeDistOfLaw_deadTime_horizon_eq C _ _ hr1 hr2 hret1.1 hret2.1 y⟩
    rw [hr1, hr2]
    exact multiWordProb_deadTime_horizon_eq p hret1.1 hret2.1 Z
  · have hspec := hp.exists.choose_spec
    have hvb_eq : v_burst p = hp.exists.choose := dif_pos hp
    rw [hvb_eq]
    have habs := abs_lt.mp (lt_of_le_of_lt hspec.2.2.1 hCp)
    have h1 : gap ≤ cssLimitingThreshold C P - a := min_le_left _ _
    have h2 : gap ≤ b - cssLimitingThreshold C P := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  · intro v hv
    have hspec := hp.exists.choose_spec
    have hvb_eq : v_burst p = hp.exists.choose := dif_pos hp
    have hr := deadTimeWaitingLaw_rate hK hpIoo.1 hpIoo.2
      (le_trans (le_of_lt ha0) hv.1) (lt_of_le_of_lt hv.2 hb1)
    have hret := deadTimeWaitingLaw_returnProb hK hpIoo.1 hpIoo.2
      (le_trans (le_of_lt ha0) hv.1) (lt_of_le_of_lt hv.2 hb1)
    have hmass : ∀ ℓ, cssWitnessMassOfLaw C P K
        (deadTimeWaitingLaw hK hpIoo.1 hpIoo.2 (le_trans (le_of_lt ha0) hv.1)
          (lt_of_le_of_lt hv.2 hb1)) ℓ = cssWitnessMass C P K p v ℓ :=
      fun ℓ => cssWitnessMassOfLaw_deadTime C P hK _ hr hret.1 hret.2 ℓ
    dsimp only
    simp_rw [hmass]
    have hv_Icc : v ∈ Set.Icc ε (1 - ε) := ⟨le_trans hε_le_a hv.1, le_trans hv.2 hb_le_1mε⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · intro heq; rw [heq, hvb_eq]; exact hspec.2.1
      · intro hweq
        rw [hvb_eq]
        rcases lt_trichotomy v hp.exists.choose with hlt | heq | hgt
        · exfalso
          exact ne_of_lt (hspec.2.2.2.1 v ⟨hv_Icc.1, hlt⟩ C.barLClass C.barLClass_ne_zeroClass)
            hweq.symm
        · exact heq
        · exfalso
          exact ne_of_lt (hspec.2.2.2.2.1 v ⟨hgt, hv_Icc.2⟩ C.zeroClass C.barLClass_ne_zeroClass.symm)
            hweq
    · intro hlt ℓ hℓ0
      rw [hvb_eq] at hlt
      exact hspec.2.2.2.1 v ⟨hv_Icc.1, hlt⟩ ℓ hℓ0
    · intro hgt ℓ hℓL
      rw [hvb_eq] at hgt
      exact hspec.2.2.2.2.1 v ⟨hgt, hv_Icc.2⟩ ℓ hℓL
    · intro heq ℓ hℓ0 hℓL
      rw [heq, hvb_eq]
      exact hspec.2.2.2.2.2 ℓ hℓ0 hℓL

/-- **Main Theorem 2 (`thm:css_universal`, Main Eq. (3) — Universal CSS horizon reversal)**:
Combines the unique finite-rate crossing `v_burst(p) = v_* + O(p)` on any compact
`[ε, 1 - ε] ⊂ (0, 1)` containing `v_*` with horizon-indistinguishable endpoint separation for
genuine stationary renewal `WaitingTimeLaw`s `lawA` (`v_A = p`) and `lawB` (`v_B ∈ (v_*, 1)`). -/
theorem css_universal_reversal {K : ℕ} (hK : 2 ≤ K) {ε : ℝ}
    (hε0 : 0 < ε) (hv_lo : ε < cssLimitingThreshold C P)
    (hv_hi : cssLimitingThreshold C P < 1 - ε) :
    (∃ C_rate : ℝ, 0 ≤ C_rate ∧ ∀ᶠ p in 𝓝[>] (0 : ℝ),
      ∃! v_burst ∈ Set.Icc ε (1 - ε),
        cssWitnessMass C P K p v_burst C.zeroClass = cssWitnessMass C P K p v_burst C.barLClass ∧
        |v_burst - cssLimitingThreshold C P| ≤ C_rate * p ∧
        (∀ v ∈ Set.Ico ε v_burst, ∀ ℓ ≠ C.zeroClass,
          cssWitnessMass C P K p v ℓ < cssWitnessMass C P K p v C.zeroClass) ∧
        (∀ v ∈ Set.Ioc v_burst (1 - ε), ∀ ℓ ≠ C.barLClass,
          cssWitnessMass C P K p v ℓ < cssWitnessMass C P K p v C.barLClass) ∧
        (∀ ℓ, ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
          cssWitnessMass C P K p v_burst ℓ < cssWitnessMass C P K p v_burst C.zeroClass)) ∧
    (∀ vB : ℝ, cssLimitingThreshold C P < vB → vB < 1 →
      ∀ᶠ p in 𝓝[>] (0 : ℝ),
        ∃ (lawA lawB : WaitingTimeLaw),
          lawA.rate = p ∧ lawB.rate = p ∧
          (∀ k, 1 ≤ k → k < K → returnProb lawA.pmf k = 0 ∧ returnProb lawB.pmf k = 0) ∧
          returnProb lawA.pmf K = p ∧ returnProb lawB.pmf K = vB ∧
          (∀ Z : Fin n → Fin K → Bool,
            multiWordProb lawA.rate (returnProb lawA.pmf) Z =
            multiWordProb lawB.rate (returnProb lawB.pmf) Z) ∧
          (∀ y : Fin K → Fin r → Bool,
            cssSyndromeDistOfLaw C lawA y = cssSyndromeDistOfLaw C lawB y) ∧
          (∀ ℓ ≠ C.zeroClass,
            cssWitnessMassOfLaw C P K lawA ℓ < cssWitnessMassOfLaw C P K lawA C.zeroClass) ∧
          (∀ ℓ ≠ C.barLClass,
            cssWitnessMassOfLaw C P K lawB ℓ < cssWitnessMassOfLaw C P K lawB C.barLClass)) :=
  ⟨css_universal_crossing C P hK hε0 hv_lo hv_hi,
   fun _ hvB_lo hvB_hi => css_universal_endpoint_separation C P hK hvB_lo hvB_hi⟩

end StructuralStages

/-! ### 8. Non-vacuity check: concrete `k = 1` and `k = 2` admissible `CSSCode` instances -/

/-- Concrete `k = 1`, `d_X = 3` (`m = 1`) CSS code: the 3-qubit bit-flip repetition code
(`n = 3, r = 2`, checks `{0, 1}` and `{1, 2}`, trivial `S_X = {∅}`, `Lbar = {0, 1, 2}`). -/
def rep3CSSCode : CSSCode 3 2 where
  checkZ j := if j = 0 then {0, 1} else {1, 2}
  stabX := {∅}
  empty_mem_stabX := by simp
  symmDiff_mem_stabX := by intro s₁ s₂ h₁ h₂; simp_all
  stabX_subset_ker := by
    intro s hs j
    simp only [Finset.mem_singleton] at hs
    subst hs; simp
  no_weight_one_stab := by
    intro s hs hcard
    simp only [Finset.mem_singleton] at hs
    subst hs; simp at hcard
  halfDist := 1
  halfDist_pos := le_rfl
  dist_le := by
    intro c hc hnot
    have hne : c ≠ ∅ := fun h => hnot (by simp [h])
    have hc0 := hc 0
    have hc1 := hc 1
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at hc0 hc1
    have h01 : (0 : Fin 3) ∈ c ↔ (1 : Fin 3) ∈ c := by
      have : ∀ (b0 b1 : Bool),
          ((Finset.univ.filter fun i : Fin 3 =>
            (i = 0 ∧ b0 = true) ∨ (i = 1 ∧ b1 = true)).card % 2 = 0) → b0 = b1 := by decide
      by_cases h0 : (0 : Fin 3) ∈ c <;> by_cases h1 : (1 : Fin 3) ∈ c
      · exact ⟨fun _ => h1, fun _ => h0⟩
      · exfalso
        have hinter : c ∩ {0, 1} = {0} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hinter] at hc0; simp at hc0
      · exfalso
        have hinter : c ∩ {0, 1} = {1} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hinter] at hc0; simp at hc0
      · exact ⟨fun h => absurd h h0, fun h => absurd h h1⟩
    have h12 : (1 : Fin 3) ∈ c ↔ (2 : Fin 3) ∈ c := by
      by_cases h1 : (1 : Fin 3) ∈ c <;> by_cases h2 : (2 : Fin 3) ∈ c
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exfalso
        have hinter : c ∩ {1, 2} = {1} := by
          ext i; fin_cases i <;> simp [h1, h2]
        rw [hinter] at hc1; simp at hc1
      · exfalso
        have hinter : c ∩ {1, 2} = {2} := by
          ext i; fin_cases i <;> simp [h1, h2]
        rw [hinter] at hc1; simp at hc1
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have huniv : c = Finset.univ := by
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
      have h1 : (1 : Fin 3) ∈ c := by
        fin_cases x
        · exact h01.mp hx
        · exact hx
        · exact h12.mpr hx
      ext i; fin_cases i
      · simp [h01.mpr h1]
      · simp [h1]
      · simp [h12.mp h1]
    rw [huniv]; decide
  minLogical := Finset.univ
  minLogical_inKer := by intro j; fin_cases j <;> decide
  minLogical_not_mem_stabX := by decide
  minLogical_card := by decide

/-- Concrete `k = 2`, `d_X = 3` (`m = 1`) multi-logical CSS code: two disjoint 3-qubit repetition
blocks (`n = 6, r = 4`, encoding `2` logical qubits / `4` logical cosets). -/
def twoBlockRep3CSSCode : CSSCode 6 4 where
  checkZ j :=
    match j.val with
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {3, 4}
    | _ => {4, 5}
  stabX := {∅}
  empty_mem_stabX := by simp
  symmDiff_mem_stabX := by intro s₁ s₂ h₁ h₂; simp_all
  stabX_subset_ker := by
    intro s hs j
    simp only [Finset.mem_singleton] at hs
    subst hs; simp
  no_weight_one_stab := by
    intro s hs hcard
    simp only [Finset.mem_singleton] at hs
    subst hs; simp at hcard
  halfDist := 1
  halfDist_pos := le_rfl
  dist_le := by
    intro c hc hnot
    have hne : c ≠ ∅ := fun h => hnot (by simp [h])
    have pair_iff : ∀ (a b : Fin 6) (j : Fin 4), a ≠ b →
        (match j.val with | 0 => ({0, 1} : Finset (Fin 6)) | 1 => {1, 2} | 2 => {3, 4} | _ => {4, 5}) = {a, b} →
        (a ∈ c ↔ b ∈ c) := by
      intro a b j hab hj
      have hcj := hc j
      rw [hj] at hcj
      by_cases ha : a ∈ c <;> by_cases hb : b ∈ c
      · exact ⟨fun _ => hb, fun _ => ha⟩
      · exfalso
        have hinter : c ∩ {a, b} = {a} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · rfl
            · exact absurd hx hb
          · rintro rfl; exact ⟨ha, Or.inl rfl⟩
        rw [hinter] at hcj; simp at hcj
      · exfalso
        have hinter : c ∩ {a, b} = {b} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · exact absurd hx ha
            · rfl
          · rintro rfl; exact ⟨hb, Or.inr rfl⟩
        rw [hinter] at hcj; simp at hcj
      · exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    have h01 : (0 : Fin 6) ∈ c ↔ (1 : Fin 6) ∈ c := pair_iff 0 1 0 (by decide) rfl
    have h12 : (1 : Fin 6) ∈ c ↔ (2 : Fin 6) ∈ c := pair_iff 1 2 1 (by decide) rfl
    have h34 : (3 : Fin 6) ∈ c ↔ (4 : Fin 6) ∈ c := pair_iff 3 4 2 (by decide) rfl
    have h45 : (4 : Fin 6) ∈ c ↔ (5 : Fin 6) ∈ c := pair_iff 4 5 3 (by decide) rfl
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
    fin_cases x
    · have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ c := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hx
        · exact h01.mp hx
        · exact h12.mp (h01.mp hx)
      exact le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
    · have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ c := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact h01.mpr hx
        · exact hx
        · exact h12.mp hx
      exact le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
    · have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ c := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact h01.mpr (h12.mpr hx)
        · exact h12.mpr hx
        · exact hx
      exact le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
    · have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ c := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hx
        · exact h34.mp hx
        · exact h45.mp (h34.mp hx)
      exact le_trans (by decide : 3 ≤ ({3, 4, 5} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
    · have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ c := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact h34.mpr hx
        · exact hx
        · exact h45.mp hx
      exact le_trans (by decide : 3 ≤ ({3, 4, 5} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
    · have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ c := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact h34.mpr (h45.mpr hx)
        · exact h45.mpr hx
        · exact hx
      exact le_trans (by decide : 3 ≤ ({3, 4, 5} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
  minLogical := {0, 1, 2}
  minLogical_inKer := by intro j; fin_cases j <;> decide
  minLogical_not_mem_stabX := by decide
  minLogical_card := by decide

theorem twoBlockRep3CSSCode_card_logicalClass :
    Fintype.card twoBlockRep3CSSCode.LogicalClass = 4 := by
  have h1 : twoBlockRep3CSSCode.inKer ∅ := by intro j; fin_cases j <;> decide
  have h2 : twoBlockRep3CSSCode.inKer {0, 1, 2} := by intro j; fin_cases j <;> decide
  have h3 : twoBlockRep3CSSCode.inKer {3, 4, 5} := by intro j; fin_cases j <;> decide
  have h4 : twoBlockRep3CSSCode.inKer Finset.univ := by intro j; fin_cases j <;> decide
  let S : Finset twoBlockRep3CSSCode.LogicalClass :=
    {twoBlockRep3CSSCode.classOf ∅ h1,
     twoBlockRep3CSSCode.classOf {0, 1, 2} h2,
     twoBlockRep3CSSCode.classOf {3, 4, 5} h3,
     twoBlockRep3CSSCode.classOf Finset.univ h4}
  have hcardS : S.card = 4 := by
    have hne12 : twoBlockRep3CSSCode.classOf ∅ h1 ≠ twoBlockRep3CSSCode.classOf {0, 1, 2} h2 := by
      intro h; have := (twoBlockRep3CSSCode.classOf_eq_iff h1 h2).mp h; revert this; decide
    have hne13 : twoBlockRep3CSSCode.classOf ∅ h1 ≠ twoBlockRep3CSSCode.classOf {3, 4, 5} h3 := by
      intro h; have := (twoBlockRep3CSSCode.classOf_eq_iff h1 h3).mp h; revert this; decide
    have hne14 : twoBlockRep3CSSCode.classOf ∅ h1 ≠ twoBlockRep3CSSCode.classOf Finset.univ h4 := by
      intro h; have := (twoBlockRep3CSSCode.classOf_eq_iff h1 h4).mp h; revert this; decide
    have hne23 : twoBlockRep3CSSCode.classOf {0, 1, 2} h2 ≠ twoBlockRep3CSSCode.classOf {3, 4, 5} h3 := by
      intro h; have := (twoBlockRep3CSSCode.classOf_eq_iff h2 h3).mp h; revert this; decide
    have hne24 : twoBlockRep3CSSCode.classOf {0, 1, 2} h2 ≠ twoBlockRep3CSSCode.classOf Finset.univ h4 := by
      intro h; have := (twoBlockRep3CSSCode.classOf_eq_iff h2 h4).mp h; revert this; decide
    have hne34 : twoBlockRep3CSSCode.classOf {3, 4, 5} h3 ≠ twoBlockRep3CSSCode.classOf Finset.univ h4 := by
      intro h; have := (twoBlockRep3CSSCode.classOf_eq_iff h3 h4).mp h; revert this; decide
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
      Finset.card_insert_of_notMem (by simp [hne23, hne24]),
      Finset.card_insert_of_notMem (by simp [hne34]), Finset.card_singleton]
  have huniv : Finset.univ = S := by
    ext ℓ
    simp only [Finset.mem_univ, true_iff]
    refine Quotient.inductionOn ℓ fun ⟨c, hc⟩ => ?_
    have h01 : (0 : Fin 6) ∈ c ↔ (1 : Fin 6) ∈ c := by
      have hcj := hc 0; by_cases h0 : (0 : Fin 6) ∈ c <;> by_cases h1' : (1 : Fin 6) ∈ c
      · exact ⟨fun _ => h1', fun _ => h0⟩
      · exfalso; have : c ∩ twoBlockRep3CSSCode.checkZ 0 = {0} := by
          ext x; fin_cases x <;> simp [twoBlockRep3CSSCode, h0, h1']
        rw [this] at hcj; simp at hcj
      · exfalso; have : c ∩ twoBlockRep3CSSCode.checkZ 0 = {1} := by
          ext x; fin_cases x <;> simp [twoBlockRep3CSSCode, h0, h1']
        rw [this] at hcj; simp at hcj
      · exact ⟨fun h => absurd h h0, fun h => absurd h h1'⟩
    have h12 : (1 : Fin 6) ∈ c ↔ (2 : Fin 6) ∈ c := by
      have hcj := hc 1; by_cases h1' : (1 : Fin 6) ∈ c <;> by_cases h2' : (2 : Fin 6) ∈ c
      · exact ⟨fun _ => h2', fun _ => h1'⟩
      · exfalso; have : c ∩ twoBlockRep3CSSCode.checkZ 1 = {1} := by
          ext x; fin_cases x <;> simp [twoBlockRep3CSSCode, h1', h2']
        rw [this] at hcj; simp at hcj
      · exfalso; have : c ∩ twoBlockRep3CSSCode.checkZ 1 = {2} := by
          ext x; fin_cases x <;> simp [twoBlockRep3CSSCode, h1', h2']
        rw [this] at hcj; simp at hcj
      · exact ⟨fun h => absurd h h1', fun h => absurd h h2'⟩
    have h34 : (3 : Fin 6) ∈ c ↔ (4 : Fin 6) ∈ c := by
      have hcj := hc 2; by_cases h3' : (3 : Fin 6) ∈ c <;> by_cases h4' : (4 : Fin 6) ∈ c
      · exact ⟨fun _ => h4', fun _ => h3'⟩
      · exfalso; have : c ∩ twoBlockRep3CSSCode.checkZ 2 = {3} := by
          ext x; fin_cases x <;> simp [twoBlockRep3CSSCode, h3', h4']
        rw [this] at hcj; simp at hcj
      · exfalso; have : c ∩ twoBlockRep3CSSCode.checkZ 2 = {4} := by
          ext x; fin_cases x <;> simp [twoBlockRep3CSSCode, h3', h4']
        rw [this] at hcj; simp at hcj
      · exact ⟨fun h => absurd h h3', fun h => absurd h h4'⟩
    have h45 : (4 : Fin 6) ∈ c ↔ (5 : Fin 6) ∈ c := by
      have hcj := hc 3; by_cases h4' : (4 : Fin 6) ∈ c <;> by_cases h5' : (5 : Fin 6) ∈ c
      · exact ⟨fun _ => h5', fun _ => h4'⟩
      · exfalso; have : c ∩ twoBlockRep3CSSCode.checkZ 3 = {4} := by
          ext x; fin_cases x <;> simp [twoBlockRep3CSSCode, h4', h5']
        rw [this] at hcj; simp at hcj
      · exfalso; have : c ∩ twoBlockRep3CSSCode.checkZ 3 = {5} := by
          ext x; fin_cases x <;> simp [twoBlockRep3CSSCode, h4', h5']
        rw [this] at hcj; simp at hcj
      · exact ⟨fun h => absurd h h4', fun h => absurd h h5'⟩
    by_cases ha : (0 : Fin 6) ∈ c <;> by_cases hb : (3 : Fin 6) ∈ c
    · have hc_eq : c = Finset.univ := by
        ext x; fin_cases x <;> simp [ha, hb, h01.mp ha, h12.mp (h01.mp ha), h34.mp hb, h45.mp (h34.mp hb)]
      have hq : Quotient.mk twoBlockRep3CSSCode.logicalSetoid ⟨c, hc⟩ =
          twoBlockRep3CSSCode.classOf Finset.univ h4 := by
        change twoBlockRep3CSSCode.classOf c hc = twoBlockRep3CSSCode.classOf Finset.univ h4
        rw [twoBlockRep3CSSCode.classOf_eq_iff, hc_eq, symmDiff_self]; exact twoBlockRep3CSSCode.empty_mem_stabX
      rw [hq]; simp [S]
    · have hc_eq : c = {0, 1, 2} := by
        ext x; fin_cases x <;> simp [ha, hb, h01.mp ha, h12.mp (h01.mp ha), mt h34.mpr hb,
          mt (fun h => h34.mpr (h45.mpr h)) hb]
      have hq : Quotient.mk twoBlockRep3CSSCode.logicalSetoid ⟨c, hc⟩ =
          twoBlockRep3CSSCode.classOf {0, 1, 2} h2 := by
        change twoBlockRep3CSSCode.classOf c hc = twoBlockRep3CSSCode.classOf {0, 1, 2} h2
        rw [twoBlockRep3CSSCode.classOf_eq_iff, hc_eq, symmDiff_self]; exact twoBlockRep3CSSCode.empty_mem_stabX
      rw [hq]; simp [S]
    · have hc_eq : c = {3, 4, 5} := by
        ext x; fin_cases x <;> simp [ha, hb, mt h01.mpr ha, mt (fun h => h01.mpr (h12.mpr h)) ha,
          h34.mp hb, h45.mp (h34.mp hb)]
      have hq : Quotient.mk twoBlockRep3CSSCode.logicalSetoid ⟨c, hc⟩ =
          twoBlockRep3CSSCode.classOf {3, 4, 5} h3 := by
        change twoBlockRep3CSSCode.classOf c hc = twoBlockRep3CSSCode.classOf {3, 4, 5} h3
        rw [twoBlockRep3CSSCode.classOf_eq_iff, hc_eq, symmDiff_self]; exact twoBlockRep3CSSCode.empty_mem_stabX
      rw [hq]; simp [S]
    · have hc_eq : c = ∅ := by
        ext x; fin_cases x <;> simp [ha, hb, mt h01.mpr ha, mt (fun h => h01.mpr (h12.mpr h)) ha,
          mt h34.mpr hb, mt (fun h => h34.mpr (h45.mpr h)) hb]
      have hq : Quotient.mk twoBlockRep3CSSCode.logicalSetoid ⟨c, hc⟩ =
          twoBlockRep3CSSCode.classOf ∅ h1 := by
        change twoBlockRep3CSSCode.classOf c hc = twoBlockRep3CSSCode.classOf ∅ h1
        rw [twoBlockRep3CSSCode.classOf_eq_iff, hc_eq, symmDiff_self]; exact twoBlockRep3CSSCode.empty_mem_stabX
      rw [hq]; simp [S]
  rw [← Finset.card_univ, huniv, hcardS]

end RenewalQEC
