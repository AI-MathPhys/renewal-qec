import RenewalQEC.DistanceSlopes

/-! # F.2. Vanishing fault rates on a growing square patch -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}


theorem small_floor (K : ℕ) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), floorBase K p = p := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/(K+2))]
    with p hp h
  have h0 : 0 < p := hp
  have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < K+2)).mp h.2
  unfold floorBase quietMass
  exact min_eq_left (le_min (by nlinarith) (by nlinarith))

theorem eta_positive (w : ℕ) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < idealEta w p := by
  have h : Continuous (idealEta w) := by unfold idealEta affinity endpoint; fun_prop
  have h0 : 0 < idealEta w 0 := by norm_num [idealEta,affinity,endpoint]
  exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h0)

theorem patch_rate {w : ℕ} (hw : 0 < w) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] 0))
    (hr : Tendsto (fun d : ℕ => d*p d / Real.log (1/p d)) atTop atTop) :
    Tendsto (fun d : ℕ => idealEta w (p d) ^ (((d-1)/2)^2) / p d ^ d)
      atTop (𝓝 0) := by
  let c := 3*(w:ℝ)/16
  have hc : 0 < c := by unfold c; positivity
  have ha := (ideal_log_slope hw).eventually_const_lt
    (show c < 3*(w:ℝ)/8 by unfold c at *; linarith)
  have ht := (Real.tendsto_log_nhdsGT_zero.comp hp).eventually (eventually_le_atBot (-1))
  have hg := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [hp.eventually self_mem_nhdsWithin,hp.eventually (eta_positive w)] with d h h'
    exact div_nonneg (pow_nonneg h'.le _) (pow_nonneg (show 0 < p d from h).le _)
  filter_upwards [hp.eventually self_mem_nhdsWithin,hp.eventually (eta_positive w),
    hp.eventually ha,ht,hr.eventually (eventually_ge_atTop (32/c)),eventually_ge_atTop 6]
    with d h h' h1 h2 h3 hd
  have hp0 : 0 < p d := h
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  have h4 : Real.log (p d) ≤ -1 := h2
  have h5 : (32/c) ≤ d*p d / Real.log (1/p d) := h3
  rw [one_div,Real.log_inv] at h5
  have h6 := (div_le_div_iff₀ hc (by linarith : 0 < -Real.log (p d))).mp h5
  have h7 : c*p d < -Real.log (idealEta w (p d)) := (lt_div_iff₀ hp0).mp h1
  have h8 : (d:ℝ) ≤ 4*↑((d-1)/2) := by exact_mod_cast (by omega : d ≤ 4*((d-1)/2))
  have h9 : (d:ℝ)^2 ≤ 16*(↑((d-1)/2):ℝ)^2 := by nlinarith
  apply (Real.log_le_iff_le_exp (div_pos (pow_pos h' _) (pow_pos hp0 _))).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_pow]
  change _ ≤ -(d:ℝ)
  have h10 := mul_le_mul_of_nonneg_right h9 (mul_pos hc hp0).le
  have h11 := mul_le_mul_of_nonneg_left h7.le (sq_nonneg (↑((d-1)/2):ℝ))
  have h12 := mul_le_mul_of_nonneg_left h6 hd0
  have h13 := mul_le_mul_of_nonneg_left h4 hd0
  linarith

attribute [local instance] Geometry.fi Geometry.di Geometry.fy Geometry.dy Geometry.fl Geometry.dl
  Geometry.nl Geometry.fu Geometry.fv Geometry.dv Geometry.fw Geometry.dw

theorem sparse_patch (hk : 2 ≤ K) {w : ℕ} (hw : 0 < w)
    (G : ∀ d, 0 < d → Geometry K (((d-1)/2)^2) w d)
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] 0))
    (hr : Tendsto (fun d : ℕ => d*p d / Real.log (1/p d)) atTop atTop) :
    Tendsto (fun d => if hd : 0 < d then GeoRisk (G d hd) (p d) 0 else 0) atTop (𝓝 0) := by
  have he : ∀ᶠ d : ℕ in atTop,
      let D := if hd : 0 < d then GeoRisk (G d hd) (p d) 0 else 0
      0 ≤ D ∧ D ≤ idealEta w (p d) ^ (((d-1)/2)^2) / p d ^ d := by
    filter_upwards [eventually_gt_atTop 0,hp.eventually (small_floor K),
      hp.eventually (Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/(K+1)))] with d hd hf h
    simp only [dif_pos hd]
    let g := G d hd
    have ht := spatial_bound hk hd h.1 h.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
      g.nn g.norm g.e g.g g.r g.l g.obs (g.view (by omega)) g.same g.opp
    rw [hf] at ht
    exact ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (patch_rate hw hp hr)
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)


end
end RenewalQEC.Distance
