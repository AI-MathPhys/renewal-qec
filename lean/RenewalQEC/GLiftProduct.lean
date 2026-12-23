import RenewalQEC.GMatchedMass

/-! # G.5. Products of paired subexperiments on possibly different alphabets -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset SuppG
variable {I : Type} [Fintype I] [DecidableEq I]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

def product (a : ∀ i, X i → ℝ) (x : ∀ i, X i) := ∏ i, a i (x i)

omit [DecidableEq I] [∀ i, Fintype (X i)] in
theorem product_nn {a : ∀ i, X i → ℝ} (ha : ∀ i x, 0 ≤ a i x) (x : ∀ i, X i) :
    0 ≤ product a x := prod_nonneg fun i _ => ha i _

theorem product_total (a : ∀ i, X i → ℝ) :
    ∑ x, product a x = ∏ i, ∑ z, a i z := (Fintype.prod_sum a).symm

theorem product_overlap {a b : ∀ i, X i → ℝ} (ha : ∀ i x, 0 ≤ a i x)
    (hb : ∀ i x, 0 ≤ b i x) (t : ℝ) :
    moment (product a) (product b) t = ∏ i, moment (a i) (b i) t := by
  unfold moment
  rw [Fintype.prod_sum (fun i x => (a i x)^t*(b i x)^(1-t))]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,finsetProd_rpow _ _ (fun i _ => ha i (x i)),
    finsetProd_rpow _ _ (fun i _ => hb i (x i))]
  rfl

theorem product_dom {a : ∀ i, X i → ℝ} {b : ∀ i, Y i → ℝ}
    (ha : ∀ i x, 0 ≤ a i x) (_hb : ∀ i y, 0 ≤ b i y) (f : ∀ i, X i → Y i)
    (h : ∀ i, ∀ u : Y i → ℝ, (∀ y, 0 ≤ u y) →
      ∑ x, a i x*u (f i x) ≤ ∑ y, b i y*u y)
    (v : (∀ i, Y i) → ℝ) (hv : ∀ y, 0 ≤ v y) :
    ∑ x, product a x * v (fun i => f i (x i)) ≤ ∑ y, product b y*v y := by
  classical
  let g (x : ∀ i, X i) := fun i => f i (x i)
  have H (y : ∀ i, Y i) : bill (product a) g y ≤ product b y := by
    have he (x : ∀ i, X i) :
        (if g x = y then product a x else 0) =
          ∏ i, a i (x i)*(if f i (x i) = y i then 1 else 0) := by
      by_cases hxy : g x = y
      · rw [if_pos hxy]
        exact prod_congr rfl fun i _ => by
          rw [if_pos (show f i (x i) = y i from congrFun hxy i),mul_one]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
      rw [if_neg hxy]
      exact (prod_eq_zero (mem_univ i) (by rw [if_neg (show f i (x i) ≠ y i from hi),
        mul_zero])).symm
    unfold bill
    simp only [he]
    rw [← Fintype.prod_sum (fun i x => a i x * (if f i x = y i then 1 else 0))]
    refine prod_le_prod (fun i _ => sum_nonneg fun x _ =>
      mul_nonneg (ha i x) (ite_nonneg zero_le_one le_rfl)) (fun i _ => ?_)
    simpa using h i (fun z => if z = y i then 1 else 0)
      (fun _ => ite_nonneg zero_le_one le_rfl)
  have he : (∑ y, bill (product a) g y*v y) = ∑ x, product a x*v (g x) := by
    simp only [bill,sum_mul]
    rw [sum_comm]
    simp
  exact he.ge.trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (H y) (hv y))

end
end RenewalQEC.Distance.Surface.Match
