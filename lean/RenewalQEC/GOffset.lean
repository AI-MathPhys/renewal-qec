import RenewalQEC.GRecordExponent

/-! # G.3. A sharp half-tilt upper bound uniform in both external weights -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {A C μ l : X → ℝ} {a b Z B V : ℝ}

def shiftedBill (A C : X → ℝ) (n : ℕ) (a b : ℝ) :=
  ∑ x : Fin n → X, min (a*iidMass A x) (b*iidMass C x)

def drift (μ l : X → ℝ) := ∑ i, μ i*l i
def centeredLog (μ l : X → ℝ) (i : X) := l i - drift μ l

omit [Fintype X] in
theorem pair_weight {s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (a*exp ((1-1/2)*s)) (b*exp (-(1/2)*s)) =
      √(a*b)*exp (-(1/2*|log a-log b+s|)) := by
  have hh : √(a*b) = exp ((log a+log b)/2) := by
    rw [← log_mul ha.ne' hb.ne',Real.sqrt_eq_rpow,rpow_def_of_pos (by positivity)]
    congr 1; ring
  rw [hh,← exp_add,show a*exp ((1-1/2)*s) = exp (log a+(1-1/2)*s) by rw [exp_add,exp_log ha],
    show b*exp (-(1/2)*s) = exp (log b+ -(1/2)*s) by rw [exp_add,exp_log hb],
    ← exp_strictMono.monotone.map_min]
  congr 1
  rcases le_total 0 (log a-log b+s) with h|h
  · rw [abs_of_nonneg h,min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h,min_eq_left (by linarith)]; ring

theorem Tilt.offset (h : Tilt A C μ l Z (1/2)) (hn : Centered μ (centeredLog μ l) B V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    √((n:ℝ)+1)*shiftedBill A C n a b ≤
      2*B/(1/2*exp (-(1/2*B))*V)*√(a*b)*Z^n := by
  have hz := h.base
  have hu (x : Fin n → X) : 0 ≤ iidMass μ x := prod_nonneg fun _ _ => hn.nn _
  rcases ha.eq_or_lt with h0|h0
  · subst a; simp only [shiftedBill,zero_mul,sqrt_zero,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (sum_nonpos fun _ _ => min_le_left _ _)
  rcases hb.eq_or_lt with h1|h1
  · subst b; simp only [shiftedBill,zero_mul,sqrt_zero,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (sum_nonpos fun _ _ => min_le_right _ _)
  let u := log a-log b+(n:ℝ)*drift μ l
  have eq : shiftedBill A C n a b =
      avg μ (centeredLog μ l) n (fun s => exp (-(1/2*|u+s|))) * √(a*b) * Z^n := by
    rw [shiftedBill,avg,sum_mul,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    have ht : u+total (centeredLog μ l) x = log a-log b+total l x := by
      simp only [u,total,centeredLog,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    have hw := hu x
    rw [ht,product_weight h.left,product_weight h.right,mul_left_comm a,mul_left_comm b,
      ← mul_min_of_nonneg _ _ (by positivity : 0 ≤ Z^n*iidMass μ x),pair_weight h0 h1]
    ring
  rw [eq,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hn.top (by norm_num : (0:ℝ) < 1/2) n u) (sqrt_nonneg _)) (by positivity)

end
end RenewalQEC.Distance.SuppG
