import RenewalQEC.DistanceJoint

/-! # F.3. A logarithmic equivalent in the unbounded crossover regime -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace LargeProduct

variable {K : ℕ} {p : ℕ → ℝ}

def dp (p : ℕ → ℝ) (m : ℕ) := ((2*m+1 : ℕ) : ℝ) * p m

theorem log_scale (hk : 2 ≤ K) (hp : Tendsto p atTop (𝓝[>] 0))
    (ht : Tendsto (dp p) atTop atTop) :
    Tendsto (fun m => Real.log (jointScale K m (p m)) / dp p m) atTop (𝓝 (1/8)) := by
  have hc : 0 < (K:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < K by omega))
  have hm := (((hp.mono_right nhdsWithin_le_nhds).div_atTop ht).const_sub 1).div_const 2
  have h := ((tendsto_const_nhds (x := Real.log (2/((K:ℝ)-1)))).div_atTop ht).add
    (hm.mul ((ratio_slope K).comp hp))
  rw [show (0:ℝ)+(1-0)/2*(1/4) = 1/8 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [hp.eventually (near_low hk)] with m g
  have hr := pow_pos (div_pos g.positive.2 g.positive.1) m
  have hp' := g.hp
  simp only [Function.comp_apply,jointScale,Real.log_mul (by positivity :
    2/((K:ℝ)-1) ≠ 0) hr.ne',Real.log_pow,dp]
  push_cast
  field_simp
  ring

theorem scale_top (hk : 2 ≤ K) (hp : Tendsto p atTop (𝓝[>] 0))
    (ht : Tendsto (dp p) atTop atTop) :
    Tendsto (fun m => jointScale K m (p m)) atTop atTop := by
  have hc : 0 < (K:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < K by omega))
  have hd := Real.tendsto_exp_atTop.comp (ht.const_mul_atTop (by norm_num : (0:ℝ) < 1/16))
  apply tendsto_atTop_mono' atTop _ hd
  filter_upwards [hp.eventually (near_low hk),ht.eventually (eventually_gt_atTop 0),
    (log_scale hk hp ht).eventually_const_lt (by norm_num : (1:ℝ)/16 < 1/8)] with m g h0 h
  have ha := g.positive.1
  have hh := g.positive.2
  have hs : 0 < jointScale K m (p m) := by unfold jointScale; positivity
  exact (Real.le_log_iff_exp_le hs).mp ((lt_div_iff₀ h0).mp h).le

theorem equivalent (hk : 2 ≤ K) (hp : Tendsto p atTop (𝓝[>] 0))
    (ht : Tendsto (dp p) atTop atTop) :
    Tendsto (fun m => riskRatio K m (p m) / jointScale K m (p m)) atTop (𝓝 1) := by
  have h := (joint_equivalent hk hp).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (scale_top hk hp ht))
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  rw [← add_div,sub_add_cancel]

theorem diverges (hk : 2 ≤ K) (hp : Tendsto p atTop (𝓝[>] 0))
    (ht : Tendsto (dp p) atTop atTop) :
    Tendsto (fun m => riskRatio K m (p m)) atTop atTop ∧
    Tendsto (fun m => Real.log (riskRatio K m (p m)) / dp p m) atTop (𝓝 (1/8)) ∧
    Tendsto (fun m => idealPenalty K m (p m)) atTop (𝓝 0) := by
  have hs := scale_top hk hp ht
  have he := equivalent hk hp ht
  have hr : Tendsto (fun m => riskRatio K m (p m)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hs.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [hs.eventually (eventually_gt_atTop 0),
      he.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with m hm h'
    exact ((lt_div_iff₀ hm).mp h').le
  refine ⟨hr,?_,joint_penalty hk hp⟩
  have h := (((he.log one_ne_zero).div_atTop ht).add (log_scale hk hp ht))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_gt_atTop 0)] with m h1 h2
  rw [Real.log_div h1.ne' h2.ne',← add_div,sub_add_cancel]

end LargeProduct
end
end RenewalQEC.Methods
