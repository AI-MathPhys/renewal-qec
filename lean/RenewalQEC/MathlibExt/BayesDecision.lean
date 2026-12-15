import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Finite Bayesian Decision Theory & Randomized Minimax Excess Risk

Reusable decision-theoretic foundation for logical-coset decoding under finite syndrome spaces `Y`
and finite nonempty logical-class spaces `L`:
* `RandomizedDecoder Y L`: randomized decision rules `δ : Y → L → ℝ` with `δ y ℓ ≥ 0` and
  `∑ ℓ, δ y ℓ = 1`.
* `risk W δ` & `bayesRisk W`: unconditional block-error probability under joint record-and-class
  mass table `W : Y → L → ℝ`, and its exact Bayes-optimal value.
* `excessRisk_eq_sum`: exact nonnegative pointwise decomposition of `R(δ) - R*`, giving both
  Bayes optimality (`bayesRisk_le_risk`), nonnegativity & strict-positivity characterization of
  truncation regret (Main Eq. (7), `truncation_regret_nonneg`, `truncation_regret_pos_iff`),
  and exact attainment by a deterministic MAP decoder (`exists_bayesOptimal_decoder`).
* `max_linear_tradeoff_ge`, `max_linear_tradeoff_eq`, `minimax_single_record_two_law`, &
  `lemma_S1_asymptotic_relative_risk`: **Lemma S1** (`lem:common_minimax`, SI Section A.1) —
  universal randomized minimax lower bound `g_A g_B / (g_A + g_B)` whenever two laws favor
  distinct classes on a witness record `y₀`, exact attainment of
  `min_{t ∈ [0,1]} max(a t, b (1 - t))`, and the low-rate asymptotic relative minimax lower bound
  `a b / (B (a + b)) > 0`.
* `expected_bayes_regret_identity_nonneg`: exact expected Bayes regret identity & nonnegativity
  (SI Section C.4, `eq:supp_expected_regret`).
* `theorem_S8_uncertain_risk_paired_event` & `theorem_S8_uncertain_risk_marginal_event`:
  exact joint-event risk certification inequalities for **Theorem S8** (`thm:supp_uncertain_risk`,
  SI Section B.5).
* `prop_S4_reference_disagreement_bound`: model-free reference-decoder disagreement safety bound
  `R(δ₁) - R(δ₀) ≤ Pr(δ₁(Y) ≠ δ₀(Y))` for **Proposition S4** (`prop:supp_ref_guard`,
  SI Section B.6, `eq:supp_ref_disagreement`).
* `exists_min_over_randomizedDecoders`: compactness of the simplex of randomized decoders over
  finite `(Y, L)`, proving exact attainment (`min_δ = inf_δ`) for continuous minimax objectives
  such as worst-case absolute and relative excess risk.
-/

namespace RenewalQEC

open scoped BigOperators Topology
open Filter

/-- A (possibly randomized) logical decoder mapping each observed syndrome record `y : Y` to a
probability distribution `δ y : L → ℝ` over logical classes `L`. -/
structure RandomizedDecoder (Y L : Type*) [Fintype L] where
  prob : Y → L → ℝ
  nonneg : ∀ y ℓ, 0 ≤ prob y ℓ
  sum_one : ∀ y, ∑ ℓ : L, prob y ℓ = 1

/-- Deterministic decoder selecting `f y : L` with probability `1`. -/
def deterministicDecoder {Y L : Type*} [Fintype L] [DecidableEq L] (f : Y → L) :
    RandomizedDecoder Y L where
  prob y ℓ := if ℓ = f y then 1 else 0
  nonneg y ℓ := by split_ifs <;> norm_num
  sum_one y := by simp

/-- Unconditional block-error probability `R_W(δ) = ∑_y ∑_ℓ W(y, ℓ) (1 - δ(y, ℓ))`
for a joint syndrome-and-logical-class mass table `W : Y → L → ℝ`. -/
def risk {Y L : Type*} [Fintype Y] [Fintype L]
    (W : Y → L → ℝ) (δ : RandomizedDecoder Y L) : ℝ :=
  ∑ y : Y, ∑ ℓ : L, W y ℓ * (1 - δ.prob y ℓ)

/-- Maximum logical-class mass `max_{ℓ ∈ L} W(y, ℓ)` on syndrome record `y`. -/
noncomputable def maxClassMass {Y L : Type*} [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) (y : Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ℓ => W y ℓ)

/-- Exact Bayes-optimal risk `R_W^* = ∑_y (∑_ℓ W(y, ℓ) - max_ℓ W(y, ℓ))`. -/
noncomputable def bayesRisk {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) : ℝ :=
  ∑ y : Y, ((∑ ℓ : L, W y ℓ) - maxClassMass W y)

lemma le_maxClassMass {Y L : Type*} [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) (y : Y) (ℓ : L) :
    W y ℓ ≤ maxClassMass W y :=
  Finset.le_sup' (fun ℓ' => W y ℓ') (Finset.mem_univ ℓ)

lemma exists_eq_maxClassMass {Y L : Type*} [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) (y : Y) :
    ∃ ℓ : L, W y ℓ = maxClassMass W y := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun ℓ => W y ℓ) with ⟨ℓ, _, hℓ⟩
  exact ⟨ℓ, hℓ.symm⟩

/-- Pointwise excess risk on syndrome record `y`:
`∑_ℓ (maxClassMass W y - W y ℓ) * δ.prob y ℓ`. -/
noncomputable def recordExcessRisk {Y L : Type*} [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) (δ : RandomizedDecoder Y L) (y : Y) : ℝ :=
  ∑ ℓ : L, (maxClassMass W y - W y ℓ) * δ.prob y ℓ

lemma recordExcessRisk_nonneg {Y L : Type*} [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) (δ : RandomizedDecoder Y L) (y : Y) :
    0 ≤ recordExcessRisk W δ y := by
  refine Finset.sum_nonneg fun ℓ _ => ?_
  exact mul_nonneg (sub_nonneg.mpr (le_maxClassMass W y ℓ)) (δ.nonneg y ℓ)

/-- Exact pointwise decomposition of unconditional excess logical risk:
`R_W(δ) - R_W^* = ∑_y ∑_ℓ (max_{ℓ'} W(y, ℓ') - W(y, ℓ)) · δ(y, ℓ)`. -/
theorem excessRisk_eq_sum {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) (δ : RandomizedDecoder Y L) :
    risk W δ - bayesRisk W = ∑ y : Y, recordExcessRisk W δ y := by
  unfold risk bayesRisk recordExcessRisk
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∑ ℓ : L, W y ℓ * (1 - δ.prob y ℓ) =
      (∑ ℓ : L, W y ℓ) - ∑ ℓ : L, W y ℓ * δ.prob y ℓ := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  have h2 : ∑ ℓ : L, (maxClassMass W y - W y ℓ) * δ.prob y ℓ =
      maxClassMass W y - ∑ ℓ : L, W y ℓ * δ.prob y ℓ := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, δ.sum_one y, mul_one]
  linarith

/-- Every randomized decoder has risk at least `bayesRisk W`. -/
theorem bayesRisk_le_risk {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) (δ : RandomizedDecoder Y L) :
    bayesRisk W ≤ risk W δ := by
  have h := excessRisk_eq_sum W δ
  have hnn : 0 ≤ ∑ y : Y, recordExcessRisk W δ y :=
    Finset.sum_nonneg fun y _ => recordExcessRisk_nonneg W δ y
  linarith

/-- Nonnegativity of exact truncation regret (Main Eq. (7), `eq:rev_truncation_regret`):
evaluating any surrogate-optimal decoder `δ_Q*` under the true generating law `P` incurs
nonnegative excess risk `ΔR_trunc = R_P(δ_Q*) - R_P* ≥ 0`. -/
theorem truncation_regret_nonneg {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    (W_P : Y → L → ℝ) (δ_Q : RandomizedDecoder Y L) :
    0 ≤ risk W_P δ_Q - bayesRisk W_P :=
  sub_nonneg.mpr (bayesRisk_le_risk W_P δ_Q)

/-- Strict positivity characterization of truncation regret (Main Eq. (7) & Methods):
for any Bayes-optimal decoder `δ_P` under `W_P` and any surrogate decoder `δ_Q`,
`R_P(δ_Q) - R_P(δ_P) > 0` if and only if there exists a record `y` and a `W_P`-suboptimal class
`ℓ` (`W_P y ℓ < maxClassMass W_P y`) to which `δ_Q` assigns strictly positive probability. -/
theorem truncation_regret_pos_iff {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    (W_P : Y → L → ℝ) {δ_P : RandomizedDecoder Y L} (hP : risk W_P δ_P = bayesRisk W_P)
    (δ_Q : RandomizedDecoder Y L) :
    0 < risk W_P δ_Q - risk W_P δ_P ↔
      ∃ y ℓ, W_P y ℓ < maxClassMass W_P y ∧ 0 < δ_Q.prob y ℓ := by
  rw [hP, excessRisk_eq_sum]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hzero : ∑ y : Y, recordExcessRisk W_P δ_Q y = 0 := by
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun ℓ _ => ?_
      rcases lt_or_eq_of_le (le_maxClassMass W_P y ℓ) with hlt | heq
      · have hle0 : δ_Q.prob y ℓ ≤ 0 := hall y ℓ hlt
        have h0 : δ_Q.prob y ℓ = 0 := le_antisymm hle0 (δ_Q.nonneg y ℓ)
        rw [h0, mul_zero]
      · rw [heq, sub_self, zero_mul]
    linarith
  · rintro ⟨y₀, ℓ₀, hlt, hp⟩
    have hterm : 0 < (maxClassMass W_P y₀ - W_P y₀ ℓ₀) * δ_Q.prob y₀ ℓ₀ :=
      mul_pos (sub_pos.mpr hlt) hp
    have hrec : (maxClassMass W_P y₀ - W_P y₀ ℓ₀) * δ_Q.prob y₀ ℓ₀ ≤
        recordExcessRisk W_P δ_Q y₀ :=
      Finset.single_le_sum
        (fun ℓ _ => mul_nonneg (sub_nonneg.mpr (le_maxClassMass W_P y₀ ℓ)) (δ_Q.nonneg y₀ ℓ))
        (Finset.mem_univ ℓ₀)
    have hsum : recordExcessRisk W_P δ_Q y₀ ≤ ∑ y : Y, recordExcessRisk W_P δ_Q y :=
      Finset.single_le_sum (fun y _ => recordExcessRisk_nonneg W_P δ_Q y) (Finset.mem_univ y₀)
    linarith

/-- A deterministic MAP decoder attains `bayesRisk W` with zero excess risk. -/
theorem exists_bayesOptimal_decoder {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    [DecidableEq L] (W : Y → L → ℝ) :
    ∃ δ : RandomizedDecoder Y L, risk W δ = bayesRisk W := by
  classical
  choose f hf using fun y => exists_eq_maxClassMass W y
  refine ⟨deterministicDecoder f, ?_⟩
  have hex := excessRisk_eq_sum W (deterministicDecoder f)
  have hzero : ∑ y : Y, recordExcessRisk W (deterministicDecoder f) y = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    unfold recordExcessRisk deterministicDecoder
    simp [hf y]
  linarith

/-- `bayesRisk W ≥ 0` whenever all joint masses `W y ℓ ≥ 0`. -/
lemma bayesRisk_nonneg {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    {W : Y → L → ℝ} (hW : ∀ y ℓ, 0 ≤ W y ℓ) :
    0 ≤ bayesRisk W := by
  refine Finset.sum_nonneg fun y _ => ?_
  rcases exists_eq_maxClassMass W y with ⟨ℓ₀, hℓ₀⟩
  rw [← hℓ₀]
  have hle : W y ℓ₀ ≤ ∑ ℓ : L, W y ℓ :=
    Finset.single_le_sum (fun ℓ _ => hW y ℓ) (Finset.mem_univ ℓ₀)
  linarith

/-- Strictly positive Bayes risk whenever some record has two distinct classes of positive mass. -/
lemma bayesRisk_pos_of_two_pos_classes {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    {W : Y → L → ℝ} (hW : ∀ y ℓ, 0 ≤ W y ℓ)
    {y₀ : Y} {ℓ₁ ℓ₂ : L} (hne : ℓ₁ ≠ ℓ₂) (h1 : 0 < W y₀ ℓ₁) (h2 : 0 < W y₀ ℓ₂) :
    0 < bayesRisk W := by
  unfold bayesRisk
  have hterm_nn : ∀ y : Y, 0 ≤ (∑ ℓ : L, W y ℓ) - maxClassMass W y := by
    intro y
    rcases exists_eq_maxClassMass W y with ⟨ℓ₀, hℓ₀⟩
    rw [← hℓ₀]
    linarith [Finset.single_le_sum (fun ℓ _ => hW y ℓ) (Finset.mem_univ ℓ₀)]
  have hy0_pos : 0 < (∑ ℓ : L, W y₀ ℓ) - maxClassMass W y₀ := by
    classical
    rcases exists_eq_maxClassMass W y₀ with ⟨ℓ₀, hℓ₀⟩
    rw [← hℓ₀]
    have hother : ∃ ℓ' : L, ℓ' ≠ ℓ₀ ∧ 0 < W y₀ ℓ' := by
      by_cases h : ℓ₁ = ℓ₀
      · subst h; exact ⟨ℓ₂, hne.symm, h2⟩
      · exact ⟨ℓ₁, h, h1⟩
    rcases hother with ⟨ℓ', hℓ'ne, hℓ'pos⟩
    have hpair : W y₀ ℓ₀ + W y₀ ℓ' ≤ ∑ ℓ : L, W y₀ ℓ := by
      rw [← Finset.sum_pair hℓ'ne.symm]
      exact Finset.sum_le_univ_sum_of_nonneg (fun ℓ => hW y₀ ℓ)
    linarith
  calc 0 < (∑ ℓ : L, W y₀ ℓ) - maxClassMass W y₀ := hy0_pos
    _ ≤ ∑ y : Y, ((∑ ℓ : L, W y ℓ) - maxClassMass W y) :=
      Finset.single_le_sum (fun y _ => hterm_nn y) (Finset.mem_univ y₀)

/-- Restricting the nonnegative excess-risk sum to any subset `S ⊆ Y` gives a lower bound. -/
lemma sum_recordExcessRisk_subset_le {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    (W : Y → L → ℝ) (δ : RandomizedDecoder Y L) (S : Finset Y) :
    ∑ y ∈ S, recordExcessRisk W δ y ≤ risk W δ - bayesRisk W := by
  rw [excessRisk_eq_sum]
  exact Finset.sum_le_univ_sum_of_nonneg (recordExcessRisk_nonneg W δ)

/-- **Two-point minimax tradeoff**: for `a > 0, b > 0` and any `t ∈ [0, 1]`,
`max (a * t) (b * (1 - t)) ≥ a * b / (a + b)`, with equality at `t* = b / (a + b)`. -/
theorem max_linear_tradeoff_ge {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b / (a + b) ≤ max (a * t) (b * (1 - t)) := by
  have hab : 0 < a + b := add_pos ha hb
  by_cases h : t ≥ b / (a + b)
  · refine le_trans ?_ (le_max_left _ _)
    calc a * b / (a + b) = a * (b / (a + b)) := by ring
      _ ≤ a * t := mul_le_mul_of_nonneg_left h (le_of_lt ha)
  · push Not at h
    refine le_trans ?_ (le_max_right _ _)
    have h1 : a / (a + b) ≤ 1 - t := by
      have : 1 - b / (a + b) = a / (a + b) := by field_simp [ne_of_gt hab]; ring
      linarith
    calc a * b / (a + b) = b * (a / (a + b)) := by ring
      _ ≤ b * (1 - t) := mul_le_mul_of_nonneg_left h1 (le_of_lt hb)

theorem max_linear_tradeoff_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let tStar := b / (a + b)
    0 ≤ tStar ∧ tStar ≤ 1 ∧ max (a * tStar) (b * (1 - tStar)) = a * b / (a + b) := by
  have hab : 0 < a + b := add_pos ha hb
  have hab_ne : a + b ≠ 0 := ne_of_gt hab
  refine ⟨div_nonneg (le_of_lt hb) (le_of_lt hab), (div_le_one hab).mpr (by linarith), ?_⟩
  have h1 : a * (b / (a + b)) = a * b / (a + b) := by ring
  have h2 : b * (1 - b / (a + b)) = a * b / (a + b) := by field_simp [hab_ne]; ring
  rw [h1, h2, max_self]

/-- **Single-record two-law minimax lower bound** (used by Corollary S1 and Corollary S2):
if on record `y₀`, Law A gives every class `ℓ ≠ ℓ₀` margin at least `gA > 0` below `maxClassMass W_A y₀`,
and Law B gives class `ℓ₀` margin at least `gB > 0` below `maxClassMass W_B y₀`, then EVERY
randomized decoder `δ` satisfies `max(R_A(δ) - R_A*, R_B(δ) - R_B*) ≥ gA * gB / (gA + gB)`. -/
theorem minimax_single_record_two_law {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    [DecidableEq L]
    (W_A W_B : Y → L → ℝ) (y₀ : Y) (ℓ₀ : L) {gA gB : ℝ}
    (hgA : 0 < gA) (hgB : 0 < gB)
    (hA : ∀ ℓ, ℓ ≠ ℓ₀ → gA ≤ maxClassMass W_A y₀ - W_A y₀ ℓ)
    (hB : gB ≤ maxClassMass W_B y₀ - W_B y₀ ℓ₀)
    (δ : RandomizedDecoder Y L) :
    gA * gB / (gA + gB) ≤ max (risk W_A δ - bayesRisk W_A) (risk W_B δ - bayesRisk W_B) := by
  let t : ℝ := 1 - δ.prob y₀ ℓ₀
  have ht_sum : ∑ ℓ ∈ Finset.univ.erase ℓ₀, δ.prob y₀ ℓ = t := by
    have h := Finset.add_sum_erase Finset.univ (fun ℓ => δ.prob y₀ ℓ) (Finset.mem_univ ℓ₀)
    rw [δ.sum_one y₀] at h
    dsimp only [t]
    linarith
  have hA_bound : gA * t ≤ risk W_A δ - bayesRisk W_A := by
    calc gA * t
        = ∑ ℓ ∈ Finset.univ.erase ℓ₀, gA * δ.prob y₀ ℓ := by
          rw [← Finset.mul_sum, ht_sum]
      _ ≤ ∑ ℓ ∈ Finset.univ.erase ℓ₀, (maxClassMass W_A y₀ - W_A y₀ ℓ) * δ.prob y₀ ℓ := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          exact mul_le_mul_of_nonneg_right (hA ℓ (Finset.ne_of_mem_erase hℓ)) (δ.nonneg y₀ ℓ)
      _ ≤ recordExcessRisk W_A δ y₀ := by
          unfold recordExcessRisk
          exact Finset.sum_le_univ_sum_of_nonneg fun ℓ =>
            mul_nonneg (sub_nonneg.mpr (le_maxClassMass W_A y₀ ℓ)) (δ.nonneg y₀ ℓ)
      _ ≤ risk W_A δ - bayesRisk W_A := by
          simpa using sum_recordExcessRisk_subset_le W_A δ {y₀}
  have hB_bound : gB * (1 - t) ≤ risk W_B δ - bayesRisk W_B := by
    have h1mt : 1 - t = δ.prob y₀ ℓ₀ := by dsimp only [t]; ring
    rw [h1mt]
    calc gB * δ.prob y₀ ℓ₀
        ≤ (maxClassMass W_B y₀ - W_B y₀ ℓ₀) * δ.prob y₀ ℓ₀ :=
          mul_le_mul_of_nonneg_right hB (δ.nonneg y₀ ℓ₀)
      _ ≤ recordExcessRisk W_B δ y₀ := by
          unfold recordExcessRisk
          exact Finset.single_le_sum
            (fun ℓ _ => mul_nonneg (sub_nonneg.mpr (le_maxClassMass W_B y₀ ℓ)) (δ.nonneg y₀ ℓ))
            (Finset.mem_univ ℓ₀)
      _ ≤ risk W_B δ - bayesRisk W_B := by
          simpa using sum_recordExcessRisk_subset_le W_B δ {y₀}
  exact le_trans (max_linear_tradeoff_ge hgA hgB) (max_le_max hA_bound hB_bound)

/-- **Lemma S1, asymptotic relative-risk part** (`lem:common_minimax`, SI Section A.1):
along any low-rate sequence with positive scaling `scale j > 0` (e.g. `scale j = (p j)^γ`),
if two laws `W_A j, W_B j` exhibit witness-record margins `gA j / scale j → a > 0` and
`gB j / scale j → b > 0` and satisfy `0 < R_h*(j) ≤ B * scale j` eventually under both laws,
then for every `ε > 0` eventually EVERY randomized decoder `δ` satisfies
`max_h ((R_h(δ) - R_h*) / R_h*) ≥ a * b / (B * (a + b)) - ε`. -/
theorem lemma_S1_asymptotic_relative_risk {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    [DecidableEq L]
    (W_A W_B : ℕ → Y → L → ℝ) (y₀ : Y) (ℓ₀ : L)
    (scale gA gB : ℕ → ℝ) {a b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B)
    (hscale : ∀ᶠ j in atTop, 0 < scale j)
    (hA_margin : ∀ᶠ j in atTop, ∀ ℓ, ℓ ≠ ℓ₀ → gA j ≤ maxClassMass (W_A j) y₀ - W_A j y₀ ℓ)
    (hB_margin : ∀ᶠ j in atTop, gB j ≤ maxClassMass (W_B j) y₀ - W_B j y₀ ℓ₀)
    (hgA_lim : Tendsto (fun j => gA j / scale j) atTop (𝓝 a))
    (hgB_lim : Tendsto (fun j => gB j / scale j) atTop (𝓝 b))
    (hRA_pos : ∀ᶠ j in atTop, 0 < bayesRisk (W_A j))
    (hRB_pos : ∀ᶠ j in atTop, 0 < bayesRisk (W_B j))
    (hRA_ub : ∀ᶠ j in atTop, bayesRisk (W_A j) ≤ B * scale j)
    (hRB_ub : ∀ᶠ j in atTop, bayesRisk (W_B j) ≤ B * scale j) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ δ : RandomizedDecoder Y L,
      a * b / (B * (a + b)) - ε ≤
        max ((risk (W_A j) δ - bayesRisk (W_A j)) / bayesRisk (W_A j))
            ((risk (W_B j) δ - bayesRisk (W_B j)) / bayesRisk (W_B j)) := by
  intro ε hε
  have hab_ne : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hratio_lim :
      Tendsto (fun j => ((gA j / scale j) * (gB j / scale j)) /
        (B * (gA j / scale j + gB j / scale j)))
        atTop (𝓝 (a * b / (B * (a + b)))) := by
    refine Tendsto.div (hgA_lim.mul hgB_lim) (tendsto_const_nhds.mul (hgA_lim.add hgB_lim)) ?_
    exact mul_ne_zero hB_ne hab_ne
  have hnear : ∀ᶠ j in atTop,
      a * b / (B * (a + b)) - ε ≤
        ((gA j / scale j) * (gB j / scale j)) /
          (B * (gA j / scale j + gB j / scale j)) := by
    have hlt : a * b / (B * (a + b)) - ε < a * b / (B * (a + b)) := by linarith
    filter_upwards [hratio_lim.eventually (lt_mem_nhds hlt)] with j hj
    exact le_of_lt hj
  have hgA_pos : ∀ᶠ j in atTop, 0 < gA j / scale j := hgA_lim.eventually (lt_mem_nhds ha)
  have hgB_pos : ∀ᶠ j in atTop, 0 < gB j / scale j := hgB_lim.eventually (lt_mem_nhds hb)
  filter_upwards [hscale, hA_margin, hB_margin, hRA_pos, hRB_pos, hRA_ub, hRB_ub,
    hnear, hgA_pos, hgB_pos]
    with j hs hAm hBm hRAp hRBp hRAu hRBu hlim hga_r hgb_r δ
  have hga : 0 < gA j := by
    have := mul_pos hga_r hs
    rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
  have hgb : 0 < gB j := by
    have := mul_pos hgb_r hs
    rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
  have habs := minimax_single_record_two_law (W_A j) (W_B j) y₀ ℓ₀ hga hgb hAm hBm δ
  have hscale_ne : scale j ≠ 0 := ne_of_gt hs
  have hgab_ne : gA j + gB j ≠ 0 := ne_of_gt (add_pos hga hgb)
  have hrew : ((gA j / scale j) * (gB j / scale j)) /
      (B * (gA j / scale j + gB j / scale j)) =
      (gA j * gB j / (gA j + gB j)) / (B * scale j) := by
    field_simp [hscale_ne, hgab_ne, hB_ne]
  have hBs_pos : 0 < B * scale j := mul_pos hB hs
  have hstep1 : (gA j * gB j / (gA j + gB j)) / (B * scale j) ≤
      max ((risk (W_A j) δ - bayesRisk (W_A j)) / (B * scale j))
          ((risk (W_B j) δ - bayesRisk (W_B j)) / (B * scale j)) := by
    rcases le_total (risk (W_A j) δ - bayesRisk (W_A j)) (risk (W_B j) δ - bayesRisk (W_B j)) with h | h
    · rw [max_eq_right h] at habs
      exact le_trans (div_le_div_of_nonneg_right habs (le_of_lt hBs_pos)) (le_max_right _ _)
    · rw [max_eq_left h] at habs
      exact le_trans (div_le_div_of_nonneg_right habs (le_of_lt hBs_pos)) (le_max_left _ _)
  have hA_nn : 0 ≤ risk (W_A j) δ - bayesRisk (W_A j) := truncation_regret_nonneg (W_A j) δ
  have hB_nn : 0 ≤ risk (W_B j) δ - bayesRisk (W_B j) := truncation_regret_nonneg (W_B j) δ
  have hstep2 :
      max ((risk (W_A j) δ - bayesRisk (W_A j)) / (B * scale j))
          ((risk (W_B j) δ - bayesRisk (W_B j)) / (B * scale j)) ≤
      max ((risk (W_A j) δ - bayesRisk (W_A j)) / bayesRisk (W_A j))
          ((risk (W_B j) δ - bayesRisk (W_B j)) / bayesRisk (W_B j)) :=
    max_le_max (div_le_div_of_nonneg_left hA_nn hRAp hRAu)
               (div_le_div_of_nonneg_left hB_nn hRBp hRBu)
  linarith [hlim, hrew, hstep1, hstep2]

/-- **Expected Bayes regret identity & nonnegativity** (SI Section C.4, `eq:supp_expected_regret`):
for any finite candidate family `Θ`, nonnegative posterior weights `π : Θ → ℝ`, and posterior-optimal
decoder `δ_π` achieving `risk W_bar δ_π = bayesRisk W_bar` under the posterior mixture
`W_bar y ℓ = ∑ θ, π θ * W θ y ℓ`, the expected excess logical risk equals the nonnegative Jensen gap
`∑_y (∑_θ π(θ) max_ℓ W_{θ,ℓ}(y) - max_ℓ ∑_θ π(θ) W_{θ,ℓ}(y)) ≥ 0`. -/
theorem expected_bayes_regret_identity_nonneg {Θ Y L : Type*}
    [Fintype Θ] [Fintype Y] [Fintype L] [Nonempty L]
    (π : Θ → ℝ) (hπ : ∀ θ, 0 ≤ π θ) (W : Θ → Y → L → ℝ)
    (δ_π : RandomizedDecoder Y L)
    (hopt : risk (fun y ℓ => ∑ θ : Θ, π θ * W θ y ℓ) δ_π =
            bayesRisk (fun y ℓ => ∑ θ : Θ, π θ * W θ y ℓ)) :
    (∑ θ : Θ, π θ * (risk (W θ) δ_π - bayesRisk (W θ))) =
      ∑ y : Y, ((∑ θ : Θ, π θ * maxClassMass (W θ) y) -
        maxClassMass (fun y ℓ => ∑ θ : Θ, π θ * W θ y ℓ) y) ∧
    0 ≤ ∑ θ : Θ, π θ * (risk (W θ) δ_π - bayesRisk (W θ)) := by
  let Wbar : Y → L → ℝ := fun y ℓ => ∑ θ : Θ, π θ * W θ y ℓ
  have hmix_risk : ∑ θ : Θ, π θ * risk (W θ) δ_π = risk Wbar δ_π := by
    unfold risk
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp_rw [Wbar, Finset.sum_mul, mul_assoc]
  have hmix_tot : ∀ y : Y, ∑ θ : Θ, π θ * (∑ ℓ : L, W θ y ℓ) = ∑ ℓ : L, Wbar y ℓ := by
    intro y
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hopt' : risk Wbar δ_π = bayesRisk Wbar := hopt
  have hid : (∑ θ : Θ, π θ * (risk (W θ) δ_π - bayesRisk (W θ))) =
      ∑ y : Y, ((∑ θ : Θ, π θ * maxClassMass (W θ) y) - maxClassMass Wbar y) := by
    calc (∑ θ : Θ, π θ * (risk (W θ) δ_π - bayesRisk (W θ)))
        = (∑ θ : Θ, π θ * risk (W θ) δ_π) - (∑ θ : Θ, π θ * bayesRisk (W θ)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ = bayesRisk Wbar - (∑ θ : Θ, π θ * bayesRisk (W θ)) := by rw [hmix_risk, hopt']
      _ = (∑ y : Y, ((∑ ℓ : L, Wbar y ℓ) - maxClassMass Wbar y)) -
            (∑ y : Y, ∑ θ : Θ, π θ * ((∑ ℓ : L, W θ y ℓ) - maxClassMass (W θ) y)) := by
          unfold bayesRisk
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm (s := (Finset.univ : Finset Θ)) (t := (Finset.univ : Finset Y))]
      _ = ∑ y : Y, (((∑ ℓ : L, Wbar y ℓ) - maxClassMass Wbar y) -
            ∑ θ : Θ, π θ * ((∑ ℓ : L, W θ y ℓ) - maxClassMass (W θ) y)) := by
          rw [← Finset.sum_sub_distrib]
      _ = ∑ y : Y, ((∑ θ : Θ, π θ * maxClassMass (W θ) y) - maxClassMass Wbar y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hpt : (∑ θ : Θ, π θ * ((∑ ℓ : L, W θ y ℓ) - maxClassMass (W θ) y)) =
              (∑ ℓ : L, Wbar y ℓ) - ∑ θ : Θ, π θ * maxClassMass (W θ) y := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hmix_tot y]
          rw [hpt]
          ring
  have hnn : 0 ≤ ∑ θ : Θ, π θ * (risk (W θ) δ_π - bayesRisk (W θ)) :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (hπ θ) (truncation_regret_nonneg (W θ) δ_π)
  exact ⟨hid, hnn⟩

/-- **Theorem S8 (joint-event paired inequality)** (`thm:supp_uncertain_risk`, SI Section B.5):
on the joint event where the true law `θ*` lies in `C_τ`, the simultaneous lower bounds
`L i k ≤ R i k` and paired difference upper bounds `R i j - R i k ≤ U_pair i j k` hold, and the
certificate test `U_τ^{pair}(j) ≤ 0` passes, the true excess risk of decoder `j` over the best
library decoder satisfies `R θ* j - min_k R θ* k ≤ ε_abs + ε_rel * min_k R θ* k`. -/
theorem theorem_S8_uncertain_risk_paired_event {Θ J : Type*} [Fintype J] [Nonempty J]
    (R L : Θ → J → ℝ) (U_pair : Θ → J → J → ℝ)
    (C_tau : Finset Θ) (θstar : Θ) (j : J) {ε_abs ε_rel : ℝ} (hrel_nn : 0 ≤ ε_rel)
    (hmem : θstar ∈ C_tau)
    (hL : ∀ k : J, L θstar k ≤ R θstar k)
    (hU : ∀ k : J, R θstar j - R θstar k ≤ U_pair θstar j k)
    (hcert : ∀ i ∈ C_tau,
      Finset.univ.sup' Finset.univ_nonempty (fun k => U_pair i j k) -
        ε_abs - ε_rel * Finset.univ.inf' Finset.univ_nonempty (fun k => L i k) ≤ 0) :
    let R_star := Finset.univ.inf' Finset.univ_nonempty (fun k => R θstar k)
    R θstar j - R_star ≤ ε_abs + ε_rel * R_star := by
  intro R_star
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => R θstar k) with ⟨kstar, _, hkstar⟩
  have hR_le : R θstar j - R_star ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k => U_pair θstar j k) := by
    have hR_eq : R_star = R θstar kstar := hkstar
    calc R θstar j - R_star
        = R θstar j - R θstar kstar := by rw [hR_eq]
      _ ≤ U_pair θstar j kstar := hU kstar
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k => U_pair θstar j k) :=
        Finset.le_sup' (fun k => U_pair θstar j k) (Finset.mem_univ kstar)
  have hL_le : Finset.univ.inf' Finset.univ_nonempty (fun k => L θstar k) ≤ R_star := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun k _ => ?_
    exact le_trans (Finset.inf'_le (fun k' => L θstar k') (Finset.mem_univ k)) (hL k)
  have hc := hcert θstar hmem
  have hmul : ε_rel * Finset.univ.inf' Finset.univ_nonempty (fun k => L θstar k) ≤
      ε_rel * R_star := mul_le_mul_of_nonneg_left hL_le hrel_nn
  linarith

/-- **Theorem S8 (joint-event marginal inequality)** (`thm:supp_uncertain_risk`, SI Section B.5):
marginal counterpart using simultaneous bounds `L i k ≤ R i k ≤ H i k`. -/
theorem theorem_S8_uncertain_risk_marginal_event {Θ J : Type*} [Fintype J] [Nonempty J]
    (R L H : Θ → J → ℝ)
    (C_tau : Finset Θ) (θstar : Θ) (j : J) {ε_abs ε_rel : ℝ} (hrel_nn : 0 ≤ ε_rel)
    (hmem : θstar ∈ C_tau)
    (hL : ∀ k : J, L θstar k ≤ R θstar k)
    (hH : R θstar j ≤ H θstar j)
    (hcert : ∀ i ∈ C_tau,
      (H i j - Finset.univ.inf' Finset.univ_nonempty (fun k => L i k)) -
        ε_abs - ε_rel * Finset.univ.inf' Finset.univ_nonempty (fun k => L i k) ≤ 0) :
    let R_star := Finset.univ.inf' Finset.univ_nonempty (fun k => R θstar k)
    R θstar j - R_star ≤ ε_abs + ε_rel * R_star := by
  intro R_star
  have hL_le : Finset.univ.inf' Finset.univ_nonempty (fun k => L θstar k) ≤ R_star := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun k _ => ?_
    exact le_trans (Finset.inf'_le (fun k' => L θstar k') (Finset.mem_univ k)) (hL k)
  have hc := hcert θstar hmem
  have hmul : ε_rel * Finset.univ.inf' Finset.univ_nonempty (fun k => L θstar k) ≤
      ε_rel * R_star := mul_le_mul_of_nonneg_left hL_le hrel_nn
  linarith

/-- **Proposition S4 — Model-free reference-decoder disagreement safety bound**
(`prop:supp_ref_guard`, SI Section B.6, Eq. `eq:supp_ref_disagreement`):
under ANY nonnegative joint distribution `W : Y → L → ℝ` (without assuming renewal dynamics or
library membership), the risk increase of a candidate deterministic decoder `f₁` over a reference
decoder `f₀` is bounded above by the probability that the two decoders disagree:
`R(f₁) - R(f₀) ≤ ∑_{y : f₁ y ≠ f₀ y} P(Y = y)`. -/
theorem prop_S4_reference_disagreement_bound {Y L : Type*} [Fintype Y] [Fintype L] [DecidableEq L]
    (W : Y → L → ℝ) (hW : ∀ y ℓ, 0 ≤ W y ℓ) (f₀ f₁ : Y → L) :
    risk W (deterministicDecoder f₁) - risk W (deterministicDecoder f₀) ≤
      ∑ y : Y, if f₁ y ≠ f₀ y then ∑ ℓ : L, W y ℓ else 0 := by
  unfold risk deterministicDecoder
  simp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hdet : ∀ f : Y → L,
      ∑ ℓ : L, W y ℓ * (1 - if ℓ = f y then (1 : ℝ) else 0) = (∑ ℓ : L, W y ℓ) - W y (f y) := by
    intro f
    have hpt : ∀ ℓ : L, W y ℓ * (1 - if ℓ = f y then (1 : ℝ) else 0) =
        W y ℓ - if ℓ = f y then W y ℓ else 0 := by
      intro ℓ; split_ifs <;> ring
    simp [hpt, Finset.sum_sub_distrib]
  rw [hdet f₁, hdet f₀]
  by_cases h : f₁ y = f₀ y
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    have h0 : W y (f₀ y) ≤ ∑ ℓ : L, W y ℓ :=
      Finset.single_le_sum (fun ℓ _ => hW y ℓ) (Finset.mem_univ (f₀ y))
    have h1 : 0 ≤ W y (f₁ y) := hW y (f₁ y)
    linarith

/-- **Two-class binary specialization** (`L = Bool`): exact binary Bayes risk `min(W₀, W₁)`. -/
lemma maxClassMass_bool {Y : Type*} (W : Y → Bool → ℝ) (y : Y) :
    maxClassMass W y = max (W y false) (W y true) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun b _ => ?_
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_maxClassMass W y false) (le_maxClassMass W y true)

lemma bayesRisk_bool {Y : Type*} [Fintype Y] (W : Y → Bool → ℝ) :
    bayesRisk W = ∑ y : Y, min (W y false) (W y true) := by
  unfold bayesRisk
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsum : ∑ ℓ : Bool, W y ℓ = W y false + W y true := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  rw [hsum, maxClassMass_bool]
  rcases le_total (W y false) (W y true) with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

/-! ### Compactness of randomized decoders & exact `min_δ` attainment -/

/-- The compact product simplex of randomized decoder probability tables `Y → L → ℝ`. -/
def decoderSimplex (Y L : Type*) [Fintype L] : Set (Y → L → ℝ) :=
  {f | (∀ y ℓ, 0 ≤ f y ℓ) ∧ ∀ y, ∑ ℓ : L, f y ℓ = 1}

lemma isCompact_decoderSimplex (Y L : Type*) [Fintype Y] [Fintype L] :
    IsCompact (decoderSimplex Y L) := by
  let box : Set (Y → L → ℝ) :=
    Set.univ.pi fun _ : Y => Set.univ.pi fun _ : L => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : decoderSimplex Y L ⊆ box := by
    intro f ⟨hnn, hsum⟩ y _ ℓ _
    refine ⟨hnn y ℓ, ?_⟩
    have hle : f y ℓ ≤ ∑ ℓ' : L, f y ℓ' :=
      Finset.single_le_sum (fun ℓ' _ => hnn y ℓ') (Finset.mem_univ ℓ)
    linarith [hsum y]
  have hclosed : IsClosed (decoderSimplex Y L) := by
    have heq : decoderSimplex Y L =
        (⋂ y : Y, ⋂ ℓ : L, {f : Y → L → ℝ | 0 ≤ f y ℓ}) ∩
        (⋂ y : Y, {f : Y → L → ℝ | ∑ ℓ : L, f y ℓ = 1}) := by
      ext f; simp [decoderSimplex]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun y => isClosed_iInter fun ℓ =>
        isClosed_le continuous_const ((continuous_apply ℓ).comp (continuous_apply y)))
      (isClosed_iInter fun y =>
        isClosed_eq (continuous_finsetSum _ fun ℓ _ =>
          (continuous_apply ℓ).comp (continuous_apply y)) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Any continuous functional `F : (Y → L → ℝ) → ℝ` evaluated on `RandomizedDecoder Y L` attains
its exact global minimum (`min_δ = inf_δ`). -/
theorem exists_min_over_randomizedDecoders {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    {F : (Y → L → ℝ) → ℝ} (hF : Continuous F) :
    ∃ δ : RandomizedDecoder Y L,
      (∀ δ' : RandomizedDecoder Y L, F δ.prob ≤ F δ'.prob) ∧
      F δ.prob = sInf (Set.range fun δ' : RandomizedDecoder Y L => F δ'.prob) := by
  classical
  let ℓ₀ : L := Classical.arbitrary L
  let δ₀ : RandomizedDecoder Y L := deterministicDecoder (fun _ => ℓ₀)
  have hne : (decoderSimplex Y L).Nonempty := ⟨δ₀.prob, δ₀.nonneg, δ₀.sum_one⟩
  rcases (isCompact_decoderSimplex Y L).exists_isMinOn hne hF.continuousOn with
    ⟨fmin, hfmin_mem, hfmin_min⟩
  let δmin : RandomizedDecoder Y L := ⟨fmin, hfmin_mem.1, hfmin_mem.2⟩
  have hle : ∀ δ' : RandomizedDecoder Y L, F δmin.prob ≤ F δ'.prob :=
    fun δ' => hfmin_min ⟨δ'.nonneg, δ'.sum_one⟩
  refine ⟨δmin, hle, ?_⟩
  apply le_antisymm
  · refine le_csInf ⟨F δmin.prob, ⟨δmin, rfl⟩⟩ ?_
    rintro _ ⟨δ', rfl⟩; exact hle δ'
  · exact csInf_le ⟨F δmin.prob, by rintro _ ⟨δ', rfl⟩; exact hle δ'⟩ ⟨δmin, rfl⟩

/-- Continuity of `risk W` as a function of the decoder table `f : Y → L → ℝ`. -/
lemma continuous_risk_table {Y L : Type*} [Fintype Y] [Fintype L] (W : Y → L → ℝ) :
    Continuous (fun f : Y → L → ℝ => ∑ y : Y, ∑ ℓ : L, W y ℓ * (1 - f y ℓ)) :=
  continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun ℓ _ =>
    continuous_const.mul (continuous_const.sub ((continuous_apply ℓ).comp (continuous_apply y)))

end RenewalQEC
