import RenewalQEC.MethodsUniformLikelihood

/-! # B.2. Finite deterministic control of the fitted probability table

Use the unnormalized divergence so the argument also covers positive
weight tables whose sum is not exactly one.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


def dev (p q : ℝ) := p * Real.log (p/q) + q - p

theorem dev_upper {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    dev p q ≤ (p-q)^2/q := by
  unfold dev
  calc
    _ ≤ p * (p/q-1) + q - p := by
      gcongr
      exact Real.log_le_sub_one_of_pos (div_pos hp hq)
    _ = _ := by field_simp; ring

theorem dev_lower {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : p ≤ 2) (hq' : q ≤ 2) :
    (p-q)^2 ≤ 8 * dev p q := by
  have a := Real.sqrt_pos.mpr hp
  have b := Real.sqrt_pos.mpr hq
  have e := Real.sq_sqrt hp.le
  have f := Real.sq_sqrt hq.le
  have hl := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne', Real.log_sqrt hq.le, Real.log_sqrt hp.le] at hl
  have he : p * (√q / √p - 1) = √p * √q - p := by
    rw [mul_sub,mul_one,← mul_div_assoc,div_eq_iff a.ne' |>.mpr (show p*√q =
      √p*√q*√p by linear_combination -√q * e)]
  have hl' := mul_le_mul_of_nonneg_left hl hp.le
  rw [he] at hl'
  calc
    _ = (√p+√q)^2 * (√p-√q)^2 := by rw [← mul_pow, ← sq_sub_sq,e,f]
    _ ≤ 8 * (√p-√q)^2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (√p-√q)])
      (sq_nonneg _)
    _ ≤ _ := by
      unfold dev
      rw [Real.log_div hp.ne' hq.ne']
      linarith only [hl',e,f]

def divergence (P Q : Table) := ∑ y, dev (P y) (Q y)

theorem dev_contrast (b : Bool) {P : Table} (hp : ∀ y, 0 < P y)
    {a : Param} (ha : ∀ y, 0 < cells a y) :
    2 * (divergence P (cells a) - divergence P (cells (center b))) = contrast b P a := by
  have he : (∑ y, (cells a y - cells (center b) y)) = 0 := by
    rw [Finset.sum_sub_distrib,normalized,normalized,sub_self]
  unfold divergence contrast
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← add_zero
    (∑ y, -2 * (P y * Real.log (cells a y / cells (center b) y))),← mul_zero (2:ℝ),← he,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold dev
  rw [Real.log_div (hp y).ne' (ha y).ne',Real.log_div (hp y).ne' (positive b y).ne',
      Real.log_div (ha y).ne' (positive b y).ne']
  ring

end Fit
end
end RenewalQEC.Methods
