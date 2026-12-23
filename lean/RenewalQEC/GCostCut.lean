import RenewalQEC.GShiftLine

/-! # G.5. Cut and glue inequalities for complete observed segments -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


theorem sum_segment (f : Word (n+1+(k+1)) → ℝ) :
    ∑ x, f x = ∑ a : Word (n+1), ∑ b : Record k, ∑ y, f (segment a b y) := by
  rw [← (join (n+1) (k+1)).sum_comp f,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← (augment k).sum_comp (fun z => f (join _ _ (a,z))),Fintype.sum_prod_type,sum_comm]
  rfl

theorem cost_cut (hv : Valid v q r) (hw : Valid w q r) (s : Word (n+1)) (d : Word (k+1)) :
    cost v w q r (Fin.append s d) ≤ cost v w q r s * cost v w q r d := by
  obtain ⟨⟨u,b⟩,rfl⟩ := (augment k).surjective d
  rw [cost_augment]
  change cost v w q r (segment s b u) ≤ _
  unfold cost trueCost
  rw [sum_segment,sum_mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
  simp only [flip_segment]
  rw [← root_factor hv hw]
  exact join_upper hv hw _ _ _ _ _

theorem cost_glue (hv : Valid v q r) (hw : Valid w q r) (n k : ℕ) :
    bridge q*(cost v w q r (0 : Word (n+1))*cost v w q r (0 : Word (k+1))) ≤
      cost v w q r (0 : Word (n+1+(k+1))) := by
  have he : augment k (flat 2 false,0) = 0 := by
    funext i
    refine Prod.ext rfl ?_
    cases i using Fin.cases <;> simp [augment]
    rfl
  have hh : segment (0 : Word (n+1)) (0 : Record k) 0 = 0 := by
    change Fin.append _ (augment k (flat 2 false,0)) = _
    rw [he]
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left,Fin.append_right]
  rw [← he,cost_augment,← hh]
  unfold cost trueCost
  rw [sum_mul_sum,mul_sum]
  conv_rhs => rw [sum_segment]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  simp only [flip_segment,sub_zero]
  rw [← root_factor hv hw]
  exact join_lower hv hw _ _ _ _

end
end RenewalQEC.Distance.Surface.Line
