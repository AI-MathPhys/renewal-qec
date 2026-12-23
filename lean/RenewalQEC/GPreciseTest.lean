import RenewalQEC.GPreciseExp

/-! # G.1. Testing a four-letter base from two-sided log score bounds -/
namespace RenewalQEC.Distance.OneRecord.Numerical
noncomputable section
open Real Finset Interval SuppG
open Narrow (B)
variable {x y a b c d e f v w : ℝ}

variable {μ l r : Boundary → ℝ} {t : ℝ}

def H (w : ℝ) := max (2*√(0.03*(0.91+0.03*w))) (TwoRecords.H w)

theorem atoms (w : ℝ) (z : Boundary) :
    A 2 0.03 w z = edgePair (0.91+0.03*w) (0.03*(1-w)) (0.03*w) z/H w := by
  rw [A,TwoRecords.quiet]
  rfl

structure Test (w : ℝ) (μ l r : Boundary → ℝ) : Prop where
  int : w ∈ Set.Ioo (0:ℝ) 1
  pos : ∀ i, 0 < μ i
  one : ∑ i, μ i = 1
  lo : ∀ i, Score (μ i) (A 2 0.03 0.03 i) (l i)
  hi : ∀ i, Score (μ i) (A 2 0.03 w (toggle true i)) (r i)

theorem Test.below (h : Test w μ l r)
    (hl : x ≤ ∑ i, μ i*(l i-tol)) (hr : x ≤ ∑ i, μ i*(r i-tol)) :
    exp x ≤ pairBase 2 0.03 0.03 w := by
  obtain ⟨u,hu,he,_⟩ := pair_min TwoRecords.model (TwoRecords.interiorJ leftJ) h.int
  rw [← he]
  exact tilted_score (f := fun i => l i-tol) (g := fun i => r i-tol)
    (fun i => (h.pos i).le) h.one (fun i => (h.lo i).1) (fun i => (h.hi i).1)
    hl hr ⟨hu.1.le,hu.2.le⟩

theorem Test.above (h : Test w μ l r) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, t*(l i+tol)+(1-t)*(r i+tol) ≤ y) :
    pairBase 2 0.03 0.03 w ≤ exp y := by
  obtain ⟨_,_,heq,hm⟩ := pair_min TwoRecords.model (TwoRecords.interiorJ leftJ) h.int
  rw [← heq]
  refine (hm t ht).trans ?_
  unfold Z moment
  calc
    _ ≤ ∑ i, μ i*exp y := by
      refine sum_le_sum fun i _ => ?_
      have hp := h.pos i
      have ht' := sub_nonneg.mpr ht.2
      have ha := posA TwoRecords.model (TwoRecords.interiorJ leftJ) i
      have hb := posA TwoRecords.model h.int (toggle true i)
      have hh := mul_le_mul (rpow_le_rpow ha.le (h.lo i).2 ht.1)
        (rpow_le_rpow hb.le (h.hi i).2 ht') (rpow_nonneg hb.le _) (rpow_nonneg (by positivity) _)
      rw [mul_rpow hp.le (exp_pos _).le,mul_rpow hp.le (exp_pos _).le,
        mul_mul_mul_comm,← rpow_add hp,show t+(1-t)=1 by ring,rpow_one,
        ← exp_mul,← exp_mul,← exp_add,mul_comm (l i+tol),mul_comm (r i+tol)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (he i)) hp.le)
    _ = _ := by rw [← sum_mul,h.one,one_mul]

theorem cap_box (hu : B a b (TwoRecords.U w)) (hr : B c d (TwoRecords.R w))
    (hv : B e f (TwoRecords.V w)) {m n : ℝ} (hi : B m n (2*√(0.03*(0.91+0.03*w))))
    (hx : 0 ≤ c) (hy : 0 ≤ a+e) :
    B (max m (2*c*(a+e))) (max n (2*d*(b+f))) (H w) := by
  have hl := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx
  have hh := mul_le_mul_of_nonneg_left hr.1 (by norm_num : (0:ℝ) ≤ 2)
  have h1 := mul_le_mul hh (add_le_add hu.1 hv.1) hy (hl.trans hh)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add hu.2 hv.2) (hy.trans (add_le_add hu.1 hv.1))
    (mul_nonneg (by norm_num) (hx.trans (hr.1.trans hr.2)))
  exact ⟨max_le_max hi.1 h1,max_le_max hi.2 h2⟩

end
end RenewalQEC.Distance.OneRecord.Numerical
