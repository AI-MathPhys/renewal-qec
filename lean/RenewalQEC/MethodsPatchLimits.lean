import RenewalQEC.MethodsPatchBound

/-! # F.2. Fixed-rate and sparse limits for the rotated patch -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Patch

variable {m K : ℕ}

theorem fixed (hk : 2 ≤ K) {p q : ℝ} (hp : 0 < p) (hr : p < 1/((K:ℝ)+1))
    (h0 : 0 ≤ q) (hq : q < 1/2) :
    Tendsto (fun m => penalty K m p q) atTop (𝓝 0) := by
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨h0,by linarith⟩
  obtain ⟨h1,h2,h3⟩ := source_regime hk hp hr
  have ha := endpoint_probability (by omega : 0 < K) 4 (p := p) (v := p)
    (renew_nn hp h2 hp (by linarith)) hq'
  have hb := endpoint_probability (by omega : 0 < K) 4 (p := p) (v := 3/4)
    (renew_nn hp h2 (by norm_num) (by norm_num)) hq'
  have hl := affinity_lt ha hb (endpoint_separation (by decide : 4 ≠ 0) hp h1 hq).ne
  have hs : floorBase K p ≤ 1 := (min_le_left _ _).trans (by linarith)
  apply superlinear_decay (M := fun m => m*m) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    hl (pow_pos h3 3)
  · intro c
    filter_upwards [eventually_ge_atTop c] with j hj
    exact Nat.mul_le_mul_right _ hj
  filter_upwards [eventually_ge_atTop 1] with j hj
  obtain ⟨h,h'⟩ := bound hk j hp hr hq'
  refine ⟨h,h'.trans ?_⟩
  rw [← pow_mul]
  exact div_le_div_of_nonneg_left (by unfold affinity; positivity)
    (pow_pos h3 _) (pow_le_pow_of_le_one h3.le hs (by omega))

theorem quadratic (hk : 2 ≤ K) {p q : ℝ} (hp : 0 < p) (hr : p < 1/((K:ℝ)+1))
    (h0 : 0 ≤ q) (hq : q < 1/2) :
    ∃ a b : ℝ, 0 < a ∧ ∀ m : ℕ, 1 ≤ m →
      penalty K m p q ≤ Real.exp (-a * ((2*m+1:ℕ):ℝ)^2 + b * ((2*m+1:ℕ):ℝ)) := by
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨h0,by linarith⟩
  obtain ⟨h1,h2,h3⟩ := source_regime hk hp hr
  have ha := endpoint_probability (by omega : 0 < K) 4 (p := p) (v := p)
    (renew_nn hp h2 hp (by linarith)) hq'
  have hb := endpoint_probability (by omega : 0 < K) 4 (p := p) (v := 3/4)
    (renew_nn hp h2 (by norm_num) (by norm_num)) hq'
  let η := affinity (endpoint 4 p q p) (endpoint 4 p q (3/4))
  have hl : η < 1 := affinity_lt ha hb (endpoint_separation (by decide : 4 ≠ 0) hp h1 hq).ne
  have hn : 0 ≤ η := by unfold η affinity; positivity
  let c := (1+η)/2
  have hc : 0 < c := by unfold c; linarith
  have hlc : c < 1 := by unfold c; linarith
  have hlog := Real.log_neg hc hlc
  refine ⟨-Real.log c / 9,-Real.log (floorBase K p),div_pos (neg_pos.mpr hlog) (by norm_num),fun m hm => ?_⟩
  refine (bound hk m hp hr hq').2.trans ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hn (show η ≤ c by unfold c; linarith) _) (pow_pos h3 _).le).trans ?_)
  apply (Real.log_le_iff_le_exp (div_pos (pow_pos hc _) (pow_pos h3 _))).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_mul]
  have hd : ((2*m+1:ℕ):ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast (by omega : 2*m+1 ≤ 3*m)
  have hs := pow_le_pow_left₀ (by positivity) hd 2
  nlinarith only [mul_le_mul_of_nonpos_right hs hlog.le]

/-- No regularity or monotonicity of p as a function of patch size is needed. -/
theorem sparse (hk : 2 ≤ K) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] 0))
    (hr : Tendsto (fun m => ((2*m+1:ℕ):ℝ) * p m / Real.log (1 / p m)) atTop atTop) :
    Tendsto (fun m => penalty K m (p m) 0) atTop (𝓝 0) := by
  let i := fun d : ℕ => (d-1)/2
  have hi : Tendsto i atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b+1)] with d hd
    unfold i; omega
  have hd : Tendsto (fun m : ℕ => 2*m+1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    omega
  have hr' : Tendsto (fun d : ℕ => d*p (i d) / Real.log (1 / p (i d))) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hr.comp hi)
    filter_upwards [(hp.comp hi).eventually (Ioo_mem_nhdsGT zero_lt_one),eventually_ge_atTop 1]
      with d hd' hd1
    have h : p (i d) ∈ Set.Ioo (0:ℝ) 1 := hd'
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (one_le_div h.1 |>.mpr h.2.le))
    apply mul_le_mul_of_nonneg_right _ h.1.le
    exact_mod_cast (by unfold i; omega : 2*i d+1 ≤ d)
  have ht : Tendsto (fun m : ℕ => idealEta 4 (p m) ^ (m*m) / p m ^ (2*m+1)) atTop (𝓝 0) := by
    have hi' (m : ℕ) : (2*m+1-1)/2 = m := by omega
    simpa only [Function.comp_def,i,hi',sq] using (patch_rate (by decide : 0 < 4) (hp.comp hi) hr').comp hd
  have hb : ∀ᶠ m in atTop, 0 ≤ penalty K m (p m) 0 ∧
      penalty K m (p m) 0 ≤ idealEta 4 (p m) ^ (m*m) / p m ^ (2*m+1) := by
    filter_upwards [hp.eventually (small_floor K),hp.eventually
      (Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/(K+1)))] with m h h'
    have h'' := bound hk m h'.1 h'.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    rw [h] at h''
    exact h''
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end Patch

end
end RenewalQEC.Methods
