import RenewalQEC.GStability
import RenewalQEC.GSharp
import RenewalQEC.IntervalOracle

/-! # C.2. Charge the linear term only on disputed boundary records. -/
namespace RenewalQEC.Distance.Law
noncomputable section
open Real Finset Interval
open scoped Classical
variable {K m : ℕ} {p : ℝ} (P Q : Law K m p)

def opposed (y : Row K m) : ℝ :=
  if P.opt y = Q.opt y then 0 else P.tab y (Q.opt y)

theorem opposed_bound : (∑ y, P.opposed Q y) ≤ P.boundaryLoss P.opt := by
  let f (y : Row K m) (x : Pattern K m) :=
    if clean x = y ∧ label x = Q.opt y ∧ P.opt y ≠ Q.opt y then iidMass P.prob x else 0
  have eq (y) : P.opposed Q y = ∑ x, f y x := by
    by_cases h : P.opt y = Q.opt y <;> simp [opposed,h,f,P.full_mass]
  simp_rw [eq]
  rw [sum_comm]
  let E := univ.image (boundaryHist (m := m) K)
  have hu : (∑ x ∈ E, ∑ y, f y x) = ∑ x, ∑ y, f y x := by
    refine sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => ?_
    unfold f
    split
    · rename_i h
      by_contra hn
      have hl := (P.mass_pos x).mp (lt_of_le_of_ne
        (prod_nonneg fun _ _ => P.prob_nn _) (Ne.symm hn))
      obtain ⟨z,rfl,_⟩ := P.disputed Q hl (by rw [h.1]; exact h.2.2)
      exact hx (mem_image_of_mem _ (mem_univ z))
    · rfl
  unfold E at hu
  rw [← hu,sum_image (boundary_inj P.posK).injOn]
  refine sum_le_sum fun z _ => ?_
  let x := boundaryHist K z
  change (∑ y, f y x) ≤ P.loss P.opt x
  rw [Fintype.sum_eq_single (clean x)]
  · unfold f
    split
    · rename_i h
      exact le_of_eq (by simp [loss, h.2.1,h.2.2])
    · exact P.loss_nn _ _
  · intro y hy
    simp [f,Ne.symm hy]

theorem localized_transfer {ε : ℝ} (he : 0 < ε) :
    risk P.tab (deterministicDecoder Q.opt) - bayesRisk P.tab ≤
      ε*P.boundaryLoss P.opt + (1+1/ε)*∑ z, ∑ t, P.balancedGap Q z t := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (P.opposed_bound Q) he.le)
    (mul_le_mul_of_nonneg_left (P.balanced_sum Q) (by positivity : 0 ≤ 1+1/ε)))
  rw [← optimal_zero P.tab,policy_loss,policy_loss,← sum_sub_distrib,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  change (if Q.opt y then P.tab y false else P.tab y true) -
    (if P.opt y then P.tab y false else P.tab y true) ≤ _
  unfold opposed
  by_cases h : P.opt y = Q.opt y
  · rw [h,if_pos rfl,mul_zero,zero_add,sub_self]
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun u _ => P.bill_nn Q y x u)
  · rw [if_neg h]
    have ht := P.class_bill Q y he h
    revert h ht
    cases P.opt y <;> cases Q.opt y <;> simp <;> intro ht <;> linarith

end
end RenewalQEC.Distance.Law
