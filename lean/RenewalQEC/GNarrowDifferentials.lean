import RenewalQEC.GNarrowDeriv

/-! # G.2. Differentiating twice along the prescribed moving tilt -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def velocity (v w : ℝ) (z : Boundary) :=
  (-1.2)*(logP v z-logP w (toggle true z))+(1-tilt v w)*(score w (toggle true z)-first w)
def acceleration (v w : ℝ) (z : Boundary) :=
  2.4*(score w (toggle true z)-first w)+(1-tilt v w)*(-(score w (toggle true z))^2-second w)

theorem deriv_T (hv : v ∈ J) : HasDerivAt T (T v*((sa v+sc v)/2)) v := by
  have ha := pos_a hv
  have hc := pos_c hv
  have ht := pos_T hv
  have hs : T v ^ 2 = α v * χ v := sq_sqrt (mul_pos ha hc).le
  convert ((deriv_a v).mul (deriv_c v)).sqrt (mul_pos ha hc).ne' using 1
  change T v * _ = _ / (2*T v)
  unfold sa sc
  field_simp
  rw [hs]

theorem deriv_first (hv : v ∈ J) : HasDerivAt first (second v) v := by
  have ht := pos_T hv
  have hs : HasDerivAt sb (-(sb v)^2) v := deriv_score hv (false,true)
  convert (hs.div_const 2).add ((hasDerivAt_const v (0.015:ℝ)).div (deriv_T hv) ht.ne') using 1
  dsimp only
  unfold second
  field_simp
  ring

theorem deriv_tilt (v w : ℝ) : HasDerivAt (tilt v) (-1.2) w := by
  simpa only [mul_one] using ((((hasDerivAt_id' w).sub_const v).const_mul (-1.2)).const_add (1/2))

theorem deriv_objective (v : ℝ) (hw : w ∈ J) (z : Boundary) :
    HasDerivAt (fun w => objective v w z) (velocity v w z) w := by
  have ht := deriv_tilt v w
  have hs := deriv_logP hw (toggle true z)
  convert (ht.mul_const (logP v z)).add ((ht.const_sub 1).mul hs) using 1
  simp only [velocity]
  ring

theorem deriv_velocity (v : ℝ) (hw : w ∈ J) (z : Boundary) :
    HasDerivAt (fun w => velocity v w z) (acceleration v w z) w := by
  have ht := deriv_tilt v w
  have hs := deriv_logP hw (toggle true z)
  have he := (deriv_score hw (toggle true z)).sub (deriv_first hw)
  convert ((hs.const_sub (logP v z)).const_mul (-1.2)).add ((ht.const_sub 1).mul he) using 1
  simp only [acceleration,Pi.sub_apply]
  ring

theorem deriv_term (v : ℝ) (hw : w ∈ J) (z : Boundary) :
    HasDerivAt (fun w => exp (objective v w z)*velocity v w z) (curv v w z) w := by
  convert (deriv_objective v hw z).exp.mul (deriv_velocity v hw z) using 1
  dsimp only [curv,coeff,offset,acceleration,velocity]
  ring

end
end RenewalQEC.Distance.Narrow
