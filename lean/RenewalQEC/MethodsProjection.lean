import RenewalQEC.MethodsTangent

/-! # B.2. Fisher projection and stability of the constrained maximizer

The bilinear form is the information metric. Its normal is the inverse
information applied to the coordinate functional for r₁. The stability
estimate needs expansion errors only at the fitted point and the
projected local optimum.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


structure MetricData where
  form : Param →ₗ[ℝ] Param →ₗ[ℝ] ℝ
  symm : ∀ x y, form x y = form y x
  normal : Param
  dual : ∀ x, form normal x = x 1
  lower : ℝ
  positive : 0 < lower
  coercive : ∀ x, lower * ‖x‖^2 ≤ form x x

namespace MetricData
variable (I : MetricData)

theorem normal_positive : 0 < I.normal 1 := by
  have hn : I.normal ≠ 0 := by
    intro hz
    have h := I.dual (fun _ => 1)
    simp [hz] at h
  rw [← I.dual I.normal]
  exact lt_of_lt_of_le (mul_pos I.positive (sq_pos_of_pos (norm_pos_iff.mpr hn))) (I.coercive _)

def shift (z : Param) := max 0 (-z 1) / I.normal 1
def project (z : Param) := z + I.shift z • I.normal

theorem coordinate (z : Param) : I.project z 1 = max 0 (z 1) := by
  simp only [project,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    div_mul_cancel₀ _ I.normal_positive.ne']
  rcases le_total 0 (z 1) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]

theorem in_half (z : Param) : I.project z ∈ half := by
  change 0 ≤ I.project z 1
  rw [I.coordinate]; exact le_max_left _ _

theorem project_zero (z : Param) : I.project z 1 = 0 ↔ z 1 ≤ 0 := by
  rw [I.coordinate,max_eq_left_iff]

theorem continuous : Continuous I.project := by
  unfold project shift
  fun_prop

def quad (z x : Param) := I.form (x-z) (x-z)

theorem separation (z x : Param) (hx : x ∈ half) :
    I.lower * ‖x - I.project z‖^2 ≤ I.quad z x - I.quad z (I.project z) := by
  let y := I.project z
  have he : 0 ≤ I.form (y-z) (x-y) := by
    have hh : y - z = I.shift z • I.normal := by simp [y,project]
    rw [hh,map_smul,LinearMap.smul_apply,smul_eq_mul,I.dual,Pi.sub_apply]
    change 0 ≤ x 1 at hx
    rcases le_total 0 (z 1) with h|h
    · simp [shift,max_eq_left (neg_nonpos.mpr h)]
    · have hz := (I.project_zero z).mpr h
      rw [show y 1 = 0 from hz,sub_zero]
      exact mul_nonneg (div_nonneg (le_max_left _ _) I.normal_positive.le) hx
  have hq : I.quad z x = I.form (x-y) (x-y) + 2*I.form (y-z) (x-y) + I.quad z y := by
    unfold quad
    rw [show x-z = (x-y)+(y-z) by abel, map_add I.form,LinearMap.add_apply,map_add,map_add,
      I.symm (x-y) (y-z)]
    ring
  change I.lower * ‖x-y‖^2 ≤ I.quad z x - I.quad z y
  linarith only [hq,he,I.coercive (x-y)]

theorem unique_min (z x : Param) (hx : x ∈ half) :
    I.quad z x ≤ I.quad z (I.project z) ↔ x = I.project z := by
  refine ⟨fun h => ?_, by rintro rfl; exact le_rfl⟩
  by_contra hn
  have hp := mul_pos I.positive (sq_pos_of_pos (norm_sub_pos_iff.mpr hn))
  linarith only [hp,h,I.separation z x hx]

/-- The local contrast may contain a center-dependent additive constant. -/
theorem stability (z x : Param) (hx : x ∈ half) (L : Param → ℝ) (c e : ℝ)
    (hfit : L x ≤ L (I.project z)) (hxerr : |L x - (I.quad z x + c)| ≤ e)
    (hperr : |L (I.project z) - (I.quad z (I.project z) + c)| ≤ e) :
    I.lower * ‖x-I.project z‖^2 ≤ 2*e := by
  linarith only [I.separation z x hx,hfit,(abs_le.mp hxerr).1,(abs_le.mp hperr).2]

end MetricData
end Fit
end
end RenewalQEC.Methods
