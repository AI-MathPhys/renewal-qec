import RenewalQEC.GNarrowCurvature

/-! # G.2. Derivatives of the three log scores and of the normalizing factor -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def slope (z : Boundary) := edgePair 0.03 (-0.03) 0.03 z

theorem pos_a (hv : v ∈ J) : 0 < α v := lt_of_lt_of_le (by norm_num) (site_a hv).1
theorem pos_b (hv : v ∈ J) : 0 < β v := lt_of_lt_of_le (by norm_num) (site_b hv).1
theorem pos_c (hv : v ∈ J) : 0 < χ v := lt_of_lt_of_le (by norm_num) (site_c hv).1
theorem pos_E (hv : v ∈ J) : 0 < E v := lt_of_lt_of_le (by norm_num) (box_E hv).1
theorem pos_T (hv : v ∈ J) : 0 < T v := lt_of_lt_of_le (by norm_num) (box_T hv).1

theorem deriv_a (v : ℝ) : HasDerivAt α 0.03 v := by
  simpa only [mul_one] using (((hasDerivAt_id' v).const_mul 0.03).const_add 0.91)
theorem deriv_b (v : ℝ) : HasDerivAt β (-0.03) v := by
  simpa [β] using (((hasDerivAt_id' v).const_sub 1).const_mul 0.03)
theorem deriv_c (v : ℝ) : HasDerivAt χ 0.03 v := by
  simpa [χ] using ((hasDerivAt_id' v).const_mul 0.03)

theorem deriv_site (v : ℝ) (z : Boundary) :
    HasDerivAt (fun v => P v z) (slope z) v := by
  rcases z with ⟨_|_,_|_⟩
  · exact deriv_a v
  · exact deriv_b v
  · exact deriv_b v
  exact deriv_c v

theorem score_eq (v : ℝ) (z : Boundary) : score v z = slope z / P v z := by
  rcases z with ⟨_|_,_|_⟩ <;> rfl

theorem deriv_score (hv : v ∈ J) (z : Boundary) :
    HasDerivAt (fun w => score w z) (-(score v z)^2) v := by
  simp only [score_eq]
  convert (hasDerivAt_const v (slope z)).div (deriv_site v z) (positive hv z).ne' using 1
  dsimp
  rw [div_pow]
  ring

theorem prod_T (hv : v ∈ J) : T v = √(α v)*√(χ v) := sqrt_mul (pos_a hv).le _

set_option maxHeartbeats 700000 in
theorem deriv_E (hv : v ∈ J) : HasDerivAt E (E v * first v) v := by
  have ha := pos_a hv
  have hb := pos_b hv
  have hc := pos_c hv
  have hd := (((deriv_b v).sqrt hb.ne').const_mul 2).mul
    (((deriv_a v).sqrt ha.ne').add ((deriv_c v).sqrt hc.ne'))
  convert hd using 1
  dsimp only [Pi.add_apply]
  rw [E,first,sb,prod_T hv,← sq_sqrt hb.le]
  rw [sqrt_sq (sqrt_nonneg _)]
  field_simp
  ring

theorem deriv_logP (hv : v ∈ J) (z : Boundary) :
    HasDerivAt (fun w => logP w z) (score v z-first v) v := by
  have ha := positive hv z
  have he := pos_E hv
  convert (((deriv_site v z).div (deriv_E hv) he.ne').log (div_pos ha he).ne') using 1
  dsimp only [Pi.div_apply]
  rw [score_eq]
  field_simp

end
end RenewalQEC.Distance.Narrow
