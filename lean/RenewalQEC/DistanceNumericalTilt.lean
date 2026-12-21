import RenewalQEC.DistanceMarkov
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # F.4. Explicit tilt for K = 2 and p = 3/100

All decimal constants below are exact rationals. Logarithm bounds only
require log 2 and the tangent inequality for log at one.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Numerical

def x : ℝ := 0.5005
def t : ℝ := Real.log (x/(1-x)) / (2*Real.log (0.94/0.03))
def a : ℝ := 0.33527
def H : ℝ := 2*Real.sqrt ((0.94-0.03/4)*0.03)
def m : ℝ := 0.999999505

theorem log32 : Real.log 32 < 3.466 := by
  rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

theorem t_bounds : 53/8 ≤ (22999:ℝ) * t ∧ 0 < t ∧ t < 1 := by
  have hd : 0 < Real.log (0.94/0.03) := Real.log_pos (by norm_num)
  have hl : Real.log (0.94/0.03) < 3.466 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (0.94:ℝ)/0.03 < 32)).trans log32
  have hu : 0.69 < Real.log (0.94/0.03) :=
    (lt_trans (by norm_num) Real.log_two_gt_d9).trans
      (Real.log_lt_log (by norm_num) (by norm_num))
  have hn := Real.log_le_sub_one_of_pos (show 0 < (x/(1-x))⁻¹ by norm_num [x])
  rw [Real.log_inv] at hn
  have hp := Real.log_le_sub_one_of_pos (show 0 < x/(1-x) by norm_num [x])
  unfold t
  unfold x at hn hp ⊢
  refine ⟨?_, div_pos (Real.log_pos (by norm_num)) (by positivity), ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem change_negative : changeLog a 0.94 0.03 x < 0 := by
  let u := a*x/0.03
  let v := a*(1-x)/0.94
  have hu : 0 < u := by norm_num [u,a,x]
  have hv : 0 < v := by norm_num [v,a,x]
  have hr : Real.log (u/v) < 3.466 :=
    (Real.log_lt_log (by positivity) (by norm_num [u,v,a,x] : u/v < 32)).trans log32
  have hm := Real.log_le_sub_one_of_pos (mul_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at hr
  rw [Real.log_mul hu.ne' hv.ne'] at hm
  change x*Real.log u + (1-x)*Real.log v < 0
  have h : u*v < 0.99651 := by norm_num [u,v,a,x]
  unfold x
  linarith

theorem sampling_base :
    a < (0.03/x)^x * (0.94/(1-x))^((1:ℝ)-x) := by
  have ha : 0 < a := by norm_num [a]
  have hx : 0 < x := by norm_num [x]
  have hv : 0 < 1-x := by norm_num [x]
  rw [← Real.log_lt_log_iff ha (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_div (by norm_num) hx.ne', Real.log_div (by norm_num) hv.ne']
  have e := change_negative
  rw [changeLog, Real.log_div (by positivity) (by norm_num),
    Real.log_div (by positivity) (by norm_num), Real.log_mul ha.ne' hx.ne',
    Real.log_mul ha.ne' hv.ne'] at e
  linarith

theorem oracle_lt : H < 0.33452 := by
  have h := Real.sq_sqrt (show 0 ≤ (0.94-0.03/4)*0.03 by norm_num)
  unfold H
  nlinarith

end Numerical
end
end RenewalQEC.Distance
