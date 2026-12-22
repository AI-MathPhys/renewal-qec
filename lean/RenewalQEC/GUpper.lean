import RenewalQEC.GSlab

/-! # G.1. An exponentially weighted concentration bound at any offset -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {μ l : X → ℝ} {B V r : ℝ}

def test (r s : ℝ) := if 0 ≤ s then 1-exp (-(r*s)) else exp (r*s)-1

theorem test_bound (hr : 0 < r) (s : ℝ) : |test r s| ≤ 1 := by
  rw [abs_le,test]
  split
  · rename_i hs
    have h := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hs))
    constructor <;> linarith [exp_pos (-(r*s))]
  · rename_i hs
    have h := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_ge hs))
    constructor <;> linarith [exp_pos (r*s)]

theorem test_rise {s t M : ℝ} (hr : 0 < r) (hst : s ≤ t) (hs : -M ≤ s) (ht : t ≤ M) :
    r*(t-s)*exp (-(r*M)) ≤ test r t-test r s := by
  have hpos {u v : ℝ} (h : u ≤ v) (hu : -M ≤ u) :
      r*(v-u)*exp (-(r*M)) ≤ exp (r*v)-exp (r*u) := by
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (r*v-r*u)) (exp_pos (r*u)).le
    rw [← exp_add,sub_add_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (show -(r*M) ≤ r*u by nlinarith)) (mul_nonneg hr.le (sub_nonneg.mpr h))
    linarith
  unfold test
  split_ifs with h1 h2
  · have h := hpos (neg_le_neg hst) (neg_le_neg ht)
    simp only [mul_neg] at h
    linarith
  · have h := hpos (show -t ≤ 0 by linarith) (neg_le_neg ht)
    have h' := hpos (le_of_not_ge h2) hs
    simp only [mul_neg,mul_zero,exp_zero] at h h'
    linarith
  · linarith
  · linarith [hpos hst hs]

theorem test_cost {s a : ℝ} (hr : 0 < r) (ha : |a| ≤ B) :
    (r*exp (-(r*B))*exp (-(r*|s|)))*a^2 ≤ a*(test r (s+a)-test r s) := by
  rw [mul_assoc r,← exp_add,show -(r*B)+ -(r*|s|) = -(r*(|s|+B)) by ring]
  have hb := (abs_nonneg a).trans ha
  have hs := abs_le.mp ((abs_add_le s a).trans (add_le_add_right ha |s|))
  have hu := abs_le.mp (show |s| ≤ |s|+B by linarith)
  rcases le_total 0 a with h|h
  · have ht := test_rise hr (show s ≤ s+a by linarith) hu.1 hs.2
    linarith only [mul_le_mul_of_nonneg_left ht h]
  · have ht := test_rise hr (show s+a ≤ s by linarith) hs.1 hu.2
    linarith only [mul_le_mul_of_nonpos_left ht h]

theorem Centered.top (h : Centered μ l B V) (hr : 0 < r) (n : ℕ) (u : ℝ) :
    √((n:ℝ)+1)*avg μ l n (fun s => exp (-(r*|u+s|))) ≤
      2*B/(r*exp (-(r*B))*V) := by
  let F := fun s => test r (u+s)
  let a := r*exp (-(r*B))*V
  let R := B*√((n:ℝ)+1)
  have hv := h.pos
  have hb := h.size
  have hR : 0 < R := by unfold R; positivity
  have h1 (s : ℝ) :
      a*exp (-(r*|u+s|)) ≤ ∑ i, μ i*(l i*(F (s+l i)-F s)) := by
    unfold a F
    rw [← h.var,mul_right_comm,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← add_assoc u s,mul_left_comm _ (μ i)]
    exact mul_le_mul_of_nonneg_left (test_cost hr (h.bound i)) (h.nn _)
  have ht := mul_le_mul_of_nonneg_left (mono (n := n) (l := l) h.nn h1)
    (by positivity : 0 ≤ (n:ℝ)+1)
  rw [← centered_exchange h.mean n F] at ht
  have ht' (s : ℝ) : R*(s*F s) ≤ s^2 + R^2 := by
    have hh := mul_le_mul_of_nonneg_left (abs_test (s := s) (test_bound hr (u+s))) hR.le
    unfold F
    nlinarith [sq_abs s,sq_nonneg (|s|-R),sq_nonneg R,sq_nonneg s]
  have hu := (mul_le_mul_of_nonneg_left ht hR.le).trans (show
      R*avg μ l (n+1) (fun s => s*F s) ≤
        avg μ l (n+1) (fun s => s^2) + avg μ l (n+1) (fun _ => R^2) by
    simp only [avg,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm R,← mul_add]
    exact mul_le_mul_of_nonneg_left (ht' _) (prod_nonneg fun _ _ => h.nn _))
  have he : avg μ l n (fun s => a*exp (-(r*|u+s|))) =
      a*avg μ l n (fun s => exp (-(r*|u+s|))) := by
    rw [avg,avg,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,second h.norm h.mean,h.var,const h.norm] at hu
  push_cast at hu
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B*((n:ℝ)+1))
  unfold R a at hu
  rw [mul_pow,sq_sqrt (by positivity)] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left h.cap (by positivity : 0 ≤ (n:ℝ)+1)]

end
end RenewalQEC.Distance.SuppG
