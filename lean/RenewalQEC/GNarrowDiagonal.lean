import RenewalQEC.GNarrowDifferentials

/-! # G.2. Normalization and the two cancellations at the diagonal -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def F (v w : ℝ) := ∑ z, exp (objective v w z)
def G (v w : ℝ) := ∑ z, exp (objective v w z)*velocity v w z

theorem exp_term (hv : v ∈ J) (hw : w ∈ J) (z : Boundary) :
    exp (objective v w z) = (P v z/E v)^(tilt v w) *
      (P w (toggle true z)/E w)^(1-tilt v w) := by
  rw [objective,exp_add,rpow_def_of_pos (div_pos (positive hv z) (pos_E hv)),
    rpow_def_of_pos (div_pos (positive hw _) (pos_E hw))]
  unfold logP
  rw [mul_comm (tilt _ _),mul_comm (1-tilt _ _)]

theorem F_eq (hv : v ∈ J) (hw : w ∈ J) : F v w = Z 2 0.03 v w (tilt v w) := by
  simp only [F,exp_term hv hw,Z,moment,Function.comp_apply,law hv,law hw]

theorem diag_term (hv : v ∈ J) (z : Boundary) :
    exp (objective v v z) = √(P v z)*√(P v (toggle true z))/E v := by
  rw [exp_term hv hv,show tilt v v = 1/2 by simp [tilt],show (1:ℝ)-1/2 = 1/2 by norm_num,
    ← sqrt_eq_rpow,← sqrt_eq_rpow,sqrt_div (positive hv z).le,
    sqrt_div (positive hv _).le,div_mul_div_comm,← sq (√(E v)),sq_sqrt (pos_E hv).le]

theorem diagonal (hv : v ∈ J) : F v v = 1 := by
  simp only [F,diag_term hv,← sum_div]
  rw [div_eq_iff (pos_E hv).ne']
  simp [Fintype.sum_prod_type,P,toggle,edgePair,E]
  ring

theorem balance (hv : v ∈ J) :
    √(α v)*(sa v+sb v-2*first v)+√(χ v)*(sb v+sc v-2*first v) = 0 := by
  have ha := pos_a hv
  have hc := pos_c hv
  have he : sa v = 0.03/√(α v)^2 := by rw [sq_sqrt ha.le]; rfl
  have hh : sc v = 0.03/√(χ v)^2 := by rw [sq_sqrt hc.le]; rfl
  rw [first,prod_T hv,he,hh]
  field_simp
  ring

theorem stationary (hv : v ∈ J) : G v v = 0 := by
  have he := congrArg (fun x : ℝ => √(β v)/(2*E v)*x) (balance hv)
  simp only [mul_zero] at he
  rw [← he]
  simp [G,Fintype.sum_prod_type,diag_term hv,velocity,tilt,score,P,edgePair,toggle]
  ring

theorem deriv_F (v : ℝ) (hw : w ∈ J) : HasDerivAt (F v) (G v w) w := by
  exact HasDerivAt.fun_sum (fun z _ => (deriv_objective v hw z).exp)

theorem deriv_G (v : ℝ) (hw : w ∈ J) : HasDerivAt (G v) (∑ z, curv v w z) w :=
  HasDerivAt.fun_sum (fun z _ => deriv_term v hw z)

end
end RenewalQEC.Distance.Narrow
