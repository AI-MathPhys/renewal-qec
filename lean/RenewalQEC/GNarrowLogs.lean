import RenewalQEC.GNarrowSites

/-! # G.2. Kernel-checked bounds on the three log scores -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

set_option maxHeartbeats 1200000 in
theorem log_a (hv : v ∈ J) : B 1.00918 1.00919 (log (α v/E v)) := by
  have h : B 2.743357 2.743361 (α v/E v) :=
    (site_a hv).div (box_E hv) (by norm_num) (by norm_num [max_def]) (by norm_num [min_def])
  apply h.log <;> norm_num [lower,upper,mid,rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1200000 in
theorem log_b (hv : v ∈ J) : B (-2.40359) (-2.40358) (log (β v/E v)) := by
  have h : B 0.09039363 0.09039375 (β v/E v) :=
    (site_b hv).div (box_E hv) (by norm_num) (by norm_num [max_def]) (by norm_num [min_def])
  apply h.log <;> norm_num [lower,upper,mid,rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1200000 in
theorem log_c (hv : v ∈ J) : B (-10.00420) (-10.00377) (log (χ v/E v)) := by
  have h : B 0.00004521035 0.00004522853 (χ v/E v) :=
    (site_c hv).div (box_E hv) (by norm_num) (by norm_num [max_def]) (by norm_num [min_def])
  apply h.log <;> norm_num [lower,upper,mid,rem,sum_range_succ,Nat.factorial]

end
end RenewalQEC.Distance.Narrow
