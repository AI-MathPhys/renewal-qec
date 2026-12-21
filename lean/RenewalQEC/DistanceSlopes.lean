import RenewalQEC.DistanceTheorems

/-! # F.2 and F.3. First-order rates as the fault probability vanishes -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

theorem slope_right {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0) (hf : f 0 = 0) :
    Tendsto (fun p => f p / p) (𝓝[>] 0) (𝓝 a) := by
  simpa only [zero_add,hf,sub_zero,smul_eq_mul,div_eq_inv_mul] using hd.tendsto_slope_zero_right

theorem endpoint_slope (w : ℕ) (f : ℝ → ℝ) (a b : ℝ)
    (hd : HasDerivAt f b 0) (hf : f 0 = a) :
    Tendsto (fun p => endpoint w p 0 (f p) / p) (𝓝[>] 0) (𝓝 ((w:ℝ)*a)) := by
  have hi := hasDerivAt_id' (0:ℝ)
  have h1 := (((hi.const_mul 2).const_sub 1).pow w).const_mul 2
  have h2 := (((hi.const_mul 4).const_sub 1).add ((hi.const_mul 4).mul hd)).pow w
  have h := ((h1.const_sub 1).add h2).div_const 4
  simp only [Pi.add_apply,Pi.mul_apply,hf,mul_zero,zero_mul,sub_zero,add_zero,one_pow] at h
  apply slope_right
  · simp only [endpoint,mul_zero,sub_zero,one_pow,one_mul,mul_one]
    convert h using 1
    ring
  · norm_num [endpoint]

def idealEta (w : ℕ) (p : ℝ) := affinity (endpoint w p 0 p) (endpoint w p 0 (3/4))

theorem eta_slope (w : ℕ) :
    Tendsto (fun p => (1-idealEta w p)/p) (𝓝[>] 0) (𝓝 (3*w/8)) := by
  let a := fun p => endpoint w p 0 p
  let b := fun p => endpoint w p 0 (3/4)
  have ha : Tendsto (fun p => a p/p) (𝓝[>] 0) (𝓝 0) := by
    simpa using endpoint_slope w (fun p => p) 0 1 (hasDerivAt_id' _) rfl
  have hb : Tendsto (fun p => b p/p) (𝓝[>] 0) (𝓝 ((w:ℝ)*(3/4))) :=
    endpoint_slope w (fun _ => 3/4) (3/4) 0 (hasDerivAt_const _ _) rfl
  have ha0 : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous a := by unfold a endpoint; fun_prop
    simpa [a,endpoint,show ((1:ℝ)-2+1)/4 = 0 by norm_num] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hb0 : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous b := by unfold b endpoint; fun_prop
    simpa [b,endpoint,show ((1:ℝ)-2+1)/4 = 0 by norm_num] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hd := (((ha0.const_sub 1).mul (hb0.const_sub 1)).sqrt).const_add 1
  have ht := (((ha.add hb).sub (ha.mul hb0)).div hd (by norm_num)).sub ((ha.mul hb).sqrt)
  simp only [sub_zero,one_mul,Real.sqrt_one,zero_add,zero_mul,mul_zero,Real.sqrt_zero] at ht
  rw [show (w:ℝ)*(3/4)/(1+1) = 3*w/8 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ha0.eventually (gt_mem_nhds zero_lt_one),
    hb0.eventually (gt_mem_nhds zero_lt_one)] with p hp h1 h2
  have hp0 : 0 < p := hp
  let r := Real.sqrt ((1-a p)*(1-b p))
  have hr : r^2 = (1-a p)*(1-b p) := Real.sq_sqrt
    (mul_nonneg (sub_nonneg.mpr (show a p < 1 from h1).le) (sub_nonneg.mpr (show b p < 1 from h2).le))
  have hr' : 0 < 1+r := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  change (a p/p+b p/p-a p/p*b p)/(1+r) - Real.sqrt (a p/p*(b p/p)) =
    (1-(Real.sqrt (a p*b p)+r))/p
  rw [div_mul_div_comm,Real.sqrt_div' _ (by positivity),Real.sqrt_mul_self hp0.le]
  field_simp
  nlinarith

theorem log_slope : Tendsto (fun p : ℝ => -Real.log (1-p)/p) (𝓝[>] 0) (𝓝 1) := by
  apply slope_right
  · simpa using (((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num)).neg
  · simp

theorem ideal_log_slope {w : ℕ} (hw : 0 < w) :
    Tendsto (fun p => -Real.log (idealEta w p)/p) (𝓝[>] 0) (𝓝 (3*w/8)) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ha := eta_slope w
  have h0 : Tendsto (fun p => 1-idealEta w p) (𝓝[>] 0) (𝓝 0) := by
    have ht := ha.mul hp
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p h
    exact div_mul_cancel₀ _ (ne_of_gt (show 0 < p from h))
  have hpos : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < 1-idealEta w p := by
    filter_upwards [self_mem_nhdsWithin,ha.eventually (lt_mem_nhds (by positivity : (0:ℝ) < 3*w/8))]
      with p h h'
    simpa using (lt_div_iff₀ (show 0 < p from h)).mp (show 0 < (1-idealEta w p)/p from h')
  have ht := (log_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨h0,hpos⟩)).mul ha
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hpos] with p h
  simp only [Function.comp_apply,sub_sub_cancel]
  field_simp

theorem ratio_slope (K : ℕ) :
    Tendsto (fun p : ℝ => Real.log ((1-K*p)/(1-K*p-p/4))/p) (𝓝[>] 0) (𝓝 (1/4)) := by
  apply slope_right
  · have hi := hasDerivAt_id' (0:ℝ)
    have hh := (hi.const_mul (K:ℝ)).const_sub 1
    have ha := hh.sub (hi.div_const 4)
    have h := (hh.div ha (by norm_num)).log (by norm_num)
    simp only [Pi.sub_apply,mul_zero,sub_zero,zero_div] at h
    convert h using 1
    norm_num
  · norm_num

/-- Scaling factor in F.3 at finite d p. -/
theorem crossover_base (K : ℕ) {p : ℕ → ℝ} {τ : ℝ}
    (hp : Tendsto p atTop (𝓝[>] 0))
    (ht : Tendsto (fun m : ℕ => ((2*m+1:ℕ):ℝ)*p m) atTop (𝓝 τ)) :
    Tendsto (fun m : ℕ => ((1-K*p m)/(1-K*p m-p m/4))^m)
      atTop (𝓝 (Real.exp (τ/8))) := by
  have h0 := hp.mono_right nhdsWithin_le_nhds
  have hm := ((ht.sub h0).div_const 2).mul ((ratio_slope K).comp hp)
  rw [show (τ-0)/2*(1/4) = τ/8 by ring] at hm
  have hh := (h0.const_mul (K:ℝ)).const_sub 1
  have ha := hh.sub (h0.div_const 4)
  refine (Real.continuous_exp.continuousAt.tendsto.comp hm).congr' ?_
  filter_upwards [hp.eventually self_mem_nhdsWithin,hh.eventually (lt_mem_nhds (a := (0:ℝ)) (by simp)),
    ha.eventually (lt_mem_nhds (a := (0:ℝ)) (by simp))] with m hp' h1 h2
  have hp0 : 0 < p m := hp'
  have h3 : 0 < 1-K*p m := h1
  have h4 : 0 < 1-K*p m-p m/4 := h2
  have he := div_pos h3 h4
  simp only [Function.comp_apply]
  rw [← Real.exp_log (pow_pos he m),Real.log_pow]
  congr 1
  push_cast
  field_simp
  ring


end
end RenewalQEC.Distance
