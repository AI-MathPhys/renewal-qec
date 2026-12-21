import RenewalQEC.MathlibExt.BayesDecision
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Supplement B. Sequential calibration on countable observation alphabets

Histories are stored newest observation first. The action is predictable,
so the observation prefix determines the past actions. No absolute
continuity between candidates is required for the confidence sequence.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω Θ A Z : Type} [MeasurableSpace Ω] [Fintype Θ]

/-- A conditional observation kernel with a fixed prior. -/
structure Library (Θ A Z : Type) [Fintype Θ] where
  prior : Θ → ℝ
  positive : ∀ j, 0 < prior j
  total : ∑ j, prior j = 1
  observe : Θ → A → Z → ℝ
  nn : ∀ j a z, 0 ≤ observe j a z
  prob : ∀ j a, HasSum (observe j a) 1
  action : List Z → A

namespace Library
variable (B : Library Θ A Z)

def like (j : Θ) : List Z → ℝ
  | [] => 1
  | z :: l => like j l * B.observe j (B.action l) z

def mix (l : List Z) := ∑ j, B.prior j * B.like j l

theorem like_nn (j : Θ) (l : List Z) : 0 ≤ B.like j l := by
  induction l with
  | nil => simp [like]
  | cons z l ih => exact mul_nonneg ih (B.nn _ _ z)

theorem mix_nn (l : List Z) : 0 ≤ B.mix l :=
  Finset.sum_nonneg fun j _ => mul_nonneg (B.positive _).le (B.like_nn j l)

theorem mix_nil : B.mix [] = 1 := by simpa [mix,like] using B.total

theorem mix_sum (l : List Z) : HasSum (fun z => B.mix (z::l)) (B.mix l) := by
  unfold mix
  refine hasSum_sum fun j _ => ?_
  simpa only [like,mul_one] using ((B.prob j (B.action l)).mul_left
    (B.like j l)).mul_left (B.prior j)

/-- The form without division counts a zero-mixture prefix as a failure
too. Such prefixes have probability zero under each candidate. -/
def retained (j : Θ) (α : ℝ) (l : List Z) := α * B.mix l < B.like j l

theorem ratio_iff (j : Θ) {α : ℝ} (ha : 0 < α) (l : List Z) (hl : 0 < B.like j l) :
    B.retained j α l ↔ B.mix l / B.like j l < 1/α := by
  rw [retained,div_lt_div_iff₀ hl ha,one_mul,mul_comm]

theorem absent (j : Θ) {α : ℝ} (ha : 0 < α) (l : List Z) (hl : B.like j l = 0) :
    ¬B.retained j α l := by
  rw [retained,hl]
  exact not_lt_of_ge (mul_nonneg ha.le (B.mix_nn _))

end Library

/-- The measurable cylinders of an observation sequence. The kernel identity
is the conditional observation hypothesis on a past-history atom. -/
structure Run (μ : Measure Ω) (B : Library Θ A Z) (truth : Θ) where
  cyl : List Z → Set Ω
  start : cyl [] = Set.univ
  refineCyl : ∀ l, (⋃ z, cyl (z::l)) = cyl l
  measurable : ∀ l, MeasurableSet (cyl l)
  conditional : ∀ l z, μ.real (cyl (z::l)) = μ.real (cyl l) * B.observe truth (B.action l) z

theorem countable_budget [Countable Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Z → Set Ω}
    {b : Z → ℝ} {c : ℝ} (hs : HasSum b c) (h : ∀ z, μ.real (f z) ≤ b z) :
    μ.real (⋃ z, f z) ≤ c := by
  have hn (z : Z) := (measureReal_nonneg (μ := μ) (s := f z)).trans (h z)
  have he := measure_iUnion_le (μ := μ) f
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ c from
    by rw [← hs.tsum_eq]; exact tsum_nonneg hn),ofReal_measureReal,← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hn hs.summable]
  exact he.trans (ENNReal.tsum_le_tsum fun z => by
    rw [← ofReal_measureReal (μ := μ) (s := f z)]
    exact ENNReal.ofReal_le_ofReal (h z))

end
end RenewalQEC.Sequential
