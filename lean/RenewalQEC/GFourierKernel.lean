import RenewalQEC.GWordCost

/-! # C.4. Exact algebra before windowing and Fourier discretization -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


theorem margin (u v t : ℝ) :
    u*(1-t)+v*t-min u v = max (u-v) 0*(1-t)+max (v-u) 0*t := by
  rcases le_total u v with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

theorem odds {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    2*cosh (log (t/(1-t))/2) = (√(t*(1-t)))⁻¹ := by
  have hv := sub_pos.mpr hu
  have h1 : exp (log (t/(1-t))/2) = √t/√(1-t) := by
    rw [← sqrt_div ht.le,Real.sqrt_eq_rpow,rpow_def_of_pos (by positivity)]
    ring_nf
  rw [cosh_eq,exp_neg,h1,sqrt_mul ht.le]
  have hx := sqrt_pos.mpr ht
  have hy := sqrt_pos.mpr hv
  field_simp
  nlinarith [sq_sqrt ht.le,sq_sqrt hv.le]

theorem kernel_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min x y = √(x*y)*exp (-|log (x/y)|/2) := by
  have hs : 0 < √(x*y) := by positivity
  apply log_injOn_pos (lt_min hx hy) (mul_pos hs (exp_pos _))
  rw [log_mul hs.ne' (exp_pos _).ne',log_exp,log_sqrt (by positivity),
    log_mul hx.ne' hy.ne',log_div hx.ne' hy.ne']
  rcases le_total x y with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr (log_le_log hx h))]
    ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr (log_le_log hy h))]
  ring

theorem fourier_kernel {A B t : ℝ} (ha : 0 < A) (hb : 0 < B) (ht : 0 < t) (hu : t < 1) :
    let z := log (A/B)
    let s := log (t/(1-t))
    min (t*A) ((1-t)*B) = √(A*B)*exp (-|z+s|/2)/(2*cosh (s/2)) := by
  have hv := sub_pos.mpr hu
  have he : log (t*A/((1-t)*B)) = log (A/B)+log (t/(1-t)) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  dsimp only
  rw [kernel_min (by positivity) (by positivity),he,odds ht hu,
    show t*A*((1-t)*B) = t*(1-t)*(A*B) by ring,sqrt_mul (by positivity),div_inv_eq_mul]
  ring

end
end RenewalQEC.Distance.TwoRecords.Words
