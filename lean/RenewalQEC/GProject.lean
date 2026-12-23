import RenewalQEC.GPadTop

/-! # G.5. Coordinate sampling with a bounded number of forced outcomes -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset Methods.Patch
open scoped Classical

theorem sample_product {I J X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype J]
    (A : I → X → ℝ) (h : ∀ i, ∑ x, A i x = 1)
    (u : J → I) (hu : Function.Injective u) (f : J → X → ℝ) :
    ∑ x : I → X, (∏ i, A i (x i))*(∏ j, f j (x (u j))) =
      ∏ j, ∑ z, A (u j) z*f j z := by
  classical
  let e := extend u hu
  let g (i : I) (z : X) := Sum.elim (fun j => f j z) (fun _ => (1:ℝ)) (e.symm i)
  have hl (j : J) (z : X) : g (e (.inl j)) z = f j z := by simp [g]
  have hr (j : Outside u) (z : X) : g (e (.inr j)) z = 1 := by simp [g]
  have he (x : I → X) : (∏ i, g i (x i)) = ∏ j, f j (x (u j)) := by
    rw [← e.prod_comp,Fintype.prod_sum_type]
    simp only [hl,hr,prod_const_one,mul_one]
    rfl
  simp only [← he,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => A i z*g i z),← e.prod_comp,Fintype.prod_sum_type]
  simp only [hl,hr,mul_one,h,prod_const_one]
  rfl

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]

theorem sample_dom {A : I → X → ℝ} {B : J → X → ℝ} (ha : ∀ i, ∑ x, A i x = 1)
    (han : ∀ i x, 0 ≤ A i x) (_hb : ∀ j x, 0 ≤ B j x)
    (u : J → I) (hu : Function.Injective u) (f : J → X → X) (c : J → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hcost : ∀ j y, c j * ∑ z, A (u j) z * (if f j z = y then 1 else 0) ≤ B j y)
    (v : (J → X) → ℝ) (hv : ∀ y, 0 ≤ v y) :
    (∏ j, c j)*(∑ x, product A x * v (fun j => f j (x (u j)))) ≤ ∑ y, product B y*v y := by
  let g (x : I → X) := fun j => f j (x (u j))
  have H (y : J → X) : (∏ j, c j)*bill (product A) g y ≤ product B y := by
    have eh (x : I → X) :
        (if g x = y then product A x else 0) =
          (∏ i, A i (x i))*∏ j, (if f j (x (u j)) = y j then (1:ℝ) else 0) := by
      by_cases e : g x = y
      · rw [if_pos e,prod_eq_one (f := fun j => if f j (x (u j)) = y j then (1:ℝ) else 0)
          (fun j _ => if_pos (congrFun e j)),mul_one]; rfl
      obtain ⟨j,hj⟩ := Function.ne_iff.mp e
      rw [if_neg e,prod_eq_zero (f := fun j => if f j (x (u j)) = y j then (1:ℝ) else 0)
        (mem_univ j) (if_neg hj),mul_zero]
    unfold bill
    simp only [eh]
    rw [sample_product A ha u hu (fun j z => if f j z = y j then 1 else 0),← prod_mul_distrib]
    refine prod_le_prod (fun j _ => mul_nonneg (hc j) (sum_nonneg fun z _ =>
      mul_nonneg (han _ _) (ite_nonneg zero_le_one le_rfl))) (fun j _ => hcost _ _)
  have he : (∑ y, bill (product A) g y*v y) = ∑ x, product A x*v (g x) := by
    simp only [bill,sum_mul]
    rw [sum_comm]
    simp
  change (∏ j, c j)*(∑ x, product A x * v (g x)) ≤ _
  rw [← he,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H y) (hv y)

end
end RenewalQEC.Distance.Surface.Match
