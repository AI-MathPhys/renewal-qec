import RenewalQEC.DistancePlateauRows

/-! # Supplement A. The exact 10/71 limit for every fixed c ≥ 1 -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau


variable {c a b : ℝ}

theorem group_sum (f : Group → ℝ) :
    (∑ t, f (group t)) = 37*f .empty + 6*f .edge + 3*f .middle + 6*f .split + 12*f .collision := by
  let term (g : Group) (t : Code) := if group t = g then f g else 0
  have he (t) : f (group t) = term .empty t + term .edge t + term .middle t +
      term .split t + term .collision t := by
    cases ht : group t <;> simp [term,ht]
  have hv (g) : (∑ t, term g t) = (countGroup g : ℝ) * f g := by
    rw [countGroup,grid_sum,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by by_cases h : group t = g <;> simp [term,h]
  obtain ⟨h1,h2,h3,h4,h5⟩ := group_counts
  simp only [he,Finset.sum_add_distrib,hv,h1,h2,h3,h4,h5]
  norm_num

theorem mixture_limit (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun p => bayesRisk (combined c a b p)) (𝓝[>] 0)
      (𝓝 (a*21+b*(27/4)+6*min a (b*(5/16)))) := by
  have ht := tendsto_finsetSum Finset.univ (fun t _ => row_limit hc ha hb t)
  rw [group_sum] at ht
  have hm : min (mixValue a b 64 4) (mixValue a b 0 24) = b/16 + min a (b*(5/16)) := by
    rw [← min_add_add_left]
    unfold mixValue
    push_cast
    congr 1 <;> ring
  simp only [value,hm] at ht
  convert ht using 1
  · ext p
    rw [bayesRisk_bool,← obsOf.sum_comp]
    rfl
  · congr 1
    unfold mixValue; push_cast; ring

theorem individual (hc : 1 ≤ c) :
    Tendsto (fun p => bayesRisk (A c p)) (𝓝[>] 0) (𝓝 21) ∧
    Tendsto (fun p => bayesRisk (B c p)) (𝓝[>] 0) (𝓝 (27/4)) := by
  have h1 := mixture_limit hc zero_le_one le_rfl
  have h2 := mixture_limit hc le_rfl zero_le_one
  have he (p : ℝ) : combined c 1 0 p = A c p := by funext y d; simp [combined,mixture]
  have hf (p : ℝ) : combined c 0 1 p = B c p := by funext y d; simp [combined,mixture]
  norm_num [he,hf] at h1 h2
  exact ⟨h1,h2⟩

theorem charge (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun p => surcharge (A c p) (B c p) a b) (𝓝[>] 0) (𝓝 (6*min a (b*(5/16)))) := by
  obtain ⟨h1,h2⟩ := individual hc
  have ht := (mixture_limit hc ha hb).sub ((h1.const_mul a).add (h2.const_mul b))
  rw [add_sub_cancel_left] at ht
  exact ht

/-- Full experiments, with v_A = p and v_B = 3/4 and independent intermediate readout. -/
theorem proportional_plateau (hc : 1 ≤ c) :
    Tendsto (fun p => minimax (experiment (source 2 p p) (c*p) 2)
      (experiment (source 2 p (3/4)) (c*p) 2)) (𝓝[>] 0) (𝓝 (10/71)) := by
  obtain ⟨ha,hb⟩ := individual hc
  have h1 := charge hc (by norm_num : (0:ℝ) ≤ 5/16) zero_le_one
  have h2 := charge hc (by norm_num : (0:ℝ) ≤ 2*(5/16)) zero_le_one
  have h3 := charge hc (by norm_num : (0:ℝ) ≤ 5/16) (by norm_num : (0:ℝ) ≤ 2)
  norm_num at h1 h2 h3
  have ht := dual_limit (A c) (B c) (by norm_num : (0:ℝ)<21)
    (by norm_num : (0:ℝ)<27/4) (by norm_num : (0:ℝ)<5/16) ha hb h1
    (by norm_num; exact h2) h3
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact scale_relative _ _ (pow_pos (show 0 < p from hp) 2)

end Plateau

end
end RenewalQEC.Distance
