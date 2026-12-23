import RenewalQEC.GContactLaw

/-! # G.5. Parallel terminal edges and the common exterior channel -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem split_measured (v r : ℝ) (u : Mask 2) (x : Bool) :
    measured 0.03 v r (u,x) =
      ∑ e, bern r e*measured 0.03 v 0 (u,x ^^ e) := by
  simp [measured,bern,add_comm]

theorem split_joint (v q r : ℝ) (x : Obs m) :
    Line.joint v q r x = ∑ e, flips r e*Line.joint v q 0 (shifted e x) := by
  unfold Line.joint
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp only [shifted,← mul_assoc,← sum_mul]
  congr 1
  simp only [flips,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Axis m =>
    fun e => bern r e * measured 0.03 v 0 (h i,x.1 i ^^ e))]
  simp only [← split_measured]

abbrev Ext (m : ℕ) := Back m × Errors m
def outside (p q r : ℝ) (z : Ext m) := ambient p q r z.1 * flips r z.2
def view (z : Ext m) (x : Obs m) := observe (shifted z.2 x) z.1

theorem view_opposite (z : Ext m) (x : Obs m) :
    view z (Line.opposite x) = opposite (view z x) := by
  rw [view,shifted_opposite,observe_opposite]; rfl

theorem outside_nn (h : Params p v q r) (z : Ext m) : 0 ≤ outside p q r z := by
  refine mul_nonneg (ambient_nn h _) (prod_nonneg ?_)
  intro i _
  unfold bern
  split
  · exact h.late.1.le
  exact sub_nonneg.mpr h.late.2.le

theorem outside_one (p q r : ℝ) (m : ℕ) : ∑ z : Ext m, outside p q r z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [outside,← mul_sum,← sum_mul,ambient_one,one_mul,flips]
  rw [← Fintype.prod_sum (fun _ : Axis m => bern r)]
  simp [bern]

theorem view_law (p v q r : ℝ) (f : Out m → ℝ) :
    (∑ o, mass p v q r o*f o) =
      ∑ z, outside p q r z*∑ x, Line.joint v q 0 x*f (view z x) := by
  rw [observe_law]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp only [split_joint v q r,sum_mul,outside,mul_assoc,← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (shifted_twice e).toPerm
    (fun x => flips r e * (Line.joint v q 0 (shifted e x)*f (observe x b))),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change flips r e * (Line.joint v q 0 (shifted e (shifted e x))*f (observe (shifted e x) b)) = _
  rw [shifted_twice e x]
  rfl

end
end RenewalQEC.Distance.Surface.Square.Column
