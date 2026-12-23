import RenewalQEC.GNarrowScore

/-! # G.2. Bounding the four exponential weights at the moving tilt -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def offset (v w : ℝ) (z : Boundary) :=
  (-1.2)*(logP v z-logP w (toggle true z))-(1-tilt v w)*first w

set_option maxHeartbeats 1500000 in
theorem large (hx : B (-0.697206) (-0.697194) x) : B 0.49797 0.49799 (exp x) := by
  apply hx.exp <;> norm_num [lower,upper,mid,rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1500000 in
theorem small (hx : B (-6.203898) (-6.203672) x) : B 0.00202150 0.00202202 (exp x) := by
  apply hx.exp <;> norm_num [lower,upper,mid,rem,sum_range_succ,Nat.factorial]

theorem input_ff (hv : v ∈ J) (hw : w ∈ J) :
    B 0.49797 0.49799 (exp (objective v w (false,false))) ∧
    B (-5.87540) (-5.87495) (offset v w (false,false)) := by
  have h1 := ((tilt_box hv hw).mul (log_a hv)).add ((reverse_box hv hw).mul (log_b hw))
  have h2 := ((B.cn (-1.2)).mul ((log_a hv).sub (log_b hw))).sub
    ((reverse_box hv hw).mul (first_box hw))
  exact ⟨large (h1.widen (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])),
    h2.widen (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])⟩

theorem input_tf (hv : v ∈ J) (hw : w ∈ J) :
    B 0.49797 0.49799 (exp (objective v w (true,false))) ∧
    B 2.31525 2.31570 (offset v w (true,false)) := by
  have h1 := ((tilt_box hv hw).mul (log_b hv)).add ((reverse_box hv hw).mul (log_a hw))
  have h2 := ((B.cn (-1.2)).mul ((log_b hv).sub (log_a hw))).sub
    ((reverse_box hv hw).mul (first_box hw))
  exact ⟨large (h1.widen (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])),
    h2.widen (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])⟩

theorem input_ft (hv : v ∈ J) (hw : w ∈ J) :
    B 0.00202150 0.00202202 (exp (objective v w (false,true))) ∧
    B (-10.90081) (-10.89985) (offset v w (false,true)) := by
  have h1 := ((tilt_box hv hw).mul (log_b hv)).add ((reverse_box hv hw).mul (log_c hw))
  have h2 := ((B.cn (-1.2)).mul ((log_b hv).sub (log_c hw))).sub
    ((reverse_box hv hw).mul (first_box hw))
  exact ⟨small (h1.widen (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])),
    h2.widen (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])⟩

theorem input_tt (hv : v ∈ J) (hw : w ∈ J) :
    B 0.00202150 0.00202202 (exp (objective v w (true,true))) ∧
    B 7.34015 7.34111 (offset v w (true,true)) := by
  have h1 := ((tilt_box hv hw).mul (log_c hv)).add ((reverse_box hv hw).mul (log_b hw))
  have h2 := ((B.cn (-1.2)).mul ((log_c hv).sub (log_b hw))).sub
    ((reverse_box hv hw).mul (first_box hw))
  exact ⟨small (h1.widen (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])),
    h2.widen (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])⟩

end
end RenewalQEC.Distance.Narrow
