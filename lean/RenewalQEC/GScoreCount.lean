import RenewalQEC.GScoreChange

/-! # G.2. Score differences as a centered count statistic -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}


theorem dot (μ f : Boundary → ℝ) (z : Words d) :
    ∑ i, total (residual μ i) z*f i =
      total f z - (d:ℝ)*∑ i, μ i*f i := by
  simp only [total,sum_mul]
  rw [sum_comm]
  simp [residual,sub_mul,sum_sub_distrib]

theorem dot_bound {f : Boundary → ℝ} (μ : Boundary → ℝ) (z : Words d)
    (h : ∀ i, |f i| ≤ x) :
    |total f z - (d:ℝ)*∑ i, μ i*f i| ≤ fluct μ z*x := by
  rw [← dot,fluct,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem fluct_center (μ ν : Boundary → ℝ) (z : Words d) :
    fluct μ z ≤ fluct ν z + (d:ℝ)*∑ i, |ν i-μ i| := by
  rw [fluct,fluct,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : total (residual μ i) z = total (residual ν i) z + d*(ν i-μ i) := by
    simp only [total,residual,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    ring
  rw [he]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)])

theorem centered (P Q : Law K m p) (t : Bool) (z : Words d) :
    total (P.contrast t) z - total (Q.contrast t) z =
      ∑ i, total (residual (P.sym t) i) z*(P.contrast t i-Q.contrast t i) := by
  rw [dot (P.sym t) (fun i => P.contrast t i-Q.contrast t i)]
  simp only [total,mul_sub,sum_sub_distrib,opposite_mean,sub_zero,mul_zero,sub_self]

theorem difference (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t : Bool) (z : Words d) :
    |total (P.contrast t) z-total (Q.contrast t) z| ≤
      fluct (P.sym t) z*(2*(p/e)*|x|) := by
  rw [centered,fluct,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (log_score h k hn t i) (abs_nonneg _)

end
end RenewalQEC.Distance.SuppG.Margin
