import RenewalQEC.GNarrowWeights

/-! # G.2. Preserving the quadratic score cancellation in the curvature -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def coeff (t s o l h : ℝ) :=
  (-1)*t*(1-t)*(s*s)+2*(1-t)*s*o+o*o+2.4*(s-l)-(1-t)*h

def curv (v w : ℝ) (z : Boundary) :=
  exp (objective v w z)*coeff (tilt v w) (score w (toggle true z)) (offset v w z)
    (first w) (second w)

set_option maxHeartbeats 3000000 in
theorem curv_ff (hv : v ∈ J) (hw : w ∈ J) :
    curv v w (false,false) ≤ 1025.91 := by
  obtain ⟨hx,ho⟩ := input_ff hv hw
  have ht := tilt_box hv hw
  have hr := reverse_box hv hw
  have hs := score_b hw
  have h1 : B (-0.251) (-0.25)
      ((-1)*tilt v w*(1-tilt v w)*(score w (toggle true (false,false))*score w (toggle true (false,false)))) :=
    ((((B.cn (-1)).mul ht).mul hr).mul (hs.mul hs)).widen
      (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])
  have h2 := (((B.cn 2).mul hr).mul hs).mul ho
  have h3 := ho.mul ho
  have h4 := (B.cn 2.4).mul (hs.sub (first_box hw))
  have h5 := hr.mul (second_box hw)
  have hh : B 2058 2060.09 (coeff (tilt v w) (score w (toggle true (false,false)))
      (offset v w (false,false)) (first w) (second w)) :=
    ((((h1.add h2).add h3).add h4).sub h5).widen (by norm_num [min_def,max_def])
      (by norm_num [min_def,max_def])
  exact (hx.mul hh).2.trans (by norm_num [max_def])

set_option maxHeartbeats 3000000 in
theorem curv_tf (hv : v ∈ J) (hw : w ∈ J) :
    curv v w (true,false) ≤ 1009.86 := by
  obtain ⟨hx,ho⟩ := input_tf hv hw
  have ht := tilt_box hv hw
  have hr := reverse_box hv hw
  have hs := score_a hw
  have h1 : B (-0.001) 0
      ((-1)*tilt v w*(1-tilt v w)*(score w (toggle true (true,false))*score w (toggle true (true,false)))) :=
    ((((B.cn (-1)).mul ht).mul hr).mul (hs.mul hs)).widen
      (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])
  have h2 := (((B.cn 2).mul hr).mul hs).mul ho
  have h3 := ho.mul ho
  have h4 := (B.cn 2.4).mul (hs.sub (first_box hw))
  have h5 := hr.mul (second_box hw)
  have hh : B 2026 2027.86 (coeff (tilt v w) (score w (toggle true (true,false)))
      (offset v w (true,false)) (first w) (second w)) :=
    ((((h1.add h2).add h3).add h4).sub h5).widen (by norm_num [min_def,max_def])
      (by norm_num [min_def,max_def])
  exact (hx.mul hh).2.trans (by norm_num [max_def])

set_option maxHeartbeats 3000000 in
theorem curv_ft (hv : v ∈ J) (hw : w ∈ J) :
    curv v w (false,true) ≤ (-2050.71) := by
  obtain ⟨hx,ho⟩ := input_ft hv hw
  have ht := tilt_box hv hw
  have hr := reverse_box hv hw
  have hs := score_c hw
  have h1 : B (-1000402) (-999598)
      ((-1)*tilt v w*(1-tilt v w)*(score w (toggle true (false,true))*score w (toggle true (false,true)))) :=
    ((((B.cn (-1)).mul ht).mul hr).mul (hs.mul hs)).widen
      (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])
  have h2 := (((B.cn 2).mul hr).mul hs).mul ho
  have h3 := ho.mul ho
  have h4 := (B.cn 2.4).mul (hs.sub (first_box hw))
  have h5 := hr.mul (second_box hw)
  have hh : B (-1015300) (-1014450) (coeff (tilt v w) (score w (toggle true (false,true)))
      (offset v w (false,true)) (first w) (second w)) :=
    ((((h1.add h2).add h3).add h4).sub h5).widen (by norm_num [min_def,max_def])
      (by norm_num [min_def,max_def])
  exact (hx.mul hh).2.trans (by norm_num [max_def])

set_option maxHeartbeats 3000000 in
theorem curv_tt (hv : v ∈ J) (hw : w ∈ J) :
    curv v w (true,true) ≤ 4.18 := by
  obtain ⟨hx,ho⟩ := input_tt hv hw
  have ht := tilt_box hv hw
  have hr := reverse_box hv hw
  have hs := score_b hw
  have h1 : B (-0.251) (-0.25)
      ((-1)*tilt v w*(1-tilt v w)*(score w (toggle true (true,true))*score w (toggle true (true,true)))) :=
    ((((B.cn (-1)).mul ht).mul hr).mul (hs.mul hs)).widen
      (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])
  have h2 := (((B.cn 2).mul hr).mul hs).mul ho
  have h3 := ho.mul ho
  have h4 := (B.cn 2.4).mul (hs.sub (first_box hw))
  have h5 := hr.mul (second_box hw)
  have hh : B 2064 2066.24 (coeff (tilt v w) (score w (toggle true (true,true)))
      (offset v w (true,true)) (first w) (second w)) :=
    ((((h1.add h2).add h3).add h4).sub h5).widen (by norm_num [min_def,max_def])
      (by norm_num [min_def,max_def])
  exact (hx.mul hh).2.trans (by norm_num [max_def])

theorem curvature (hv : v ∈ J) (hw : w ∈ J) : ∑ z, curv v w z ≤ -10.76 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  linarith only [curv_ff hv hw,curv_tf hv hw,curv_ft hv hw,curv_tt hv hw]

end
end RenewalQEC.Distance.Narrow
