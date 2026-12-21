import RenewalQEC.DistanceExpansion

/-! # F.2. Sharp expansion of the log affinity at ideal readout

The coefficient of the p^(3/2) term comes from the joint-hit term
in the Bernoulli affinity. The smooth and logarithmic remainders vanish
on this scale.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Expansion

theorem to_zero : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem sqrt_zero : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
  simpa using to_zero.sqrt

def coeff (w : ℕ) := Real.sqrt ((w:ℝ)^2 * (3*w/4))

theorem next_term (w : ℕ) :
    Tendsto (fun p => (1-idealEta w p-3*w/8*p)/(p*Real.sqrt p)) (𝓝[>] 0)
      (𝓝 (-coeff w)) := by
  have hg : Continuous (g w) := by unfold g geom; fun_prop
  have hh : Continuous (h w) := by unfold h geom; fun_prop
  have hu : Continuous (u w) := by unfold u; fun_prop
  have he := ((smooth w).hasDerivAt.sub_const (smoothPart w 0))
  have hl := (slope_right he (sub_self _)).mul sqrt_zero
  have hc := ((((hg.tendsto 0).comp to_zero).pow 2).mul ((hh.tendsto 0).comp to_zero)).sqrt
  have ht := hl.sub hc
  rw [mul_zero,zero_sub,(origin w).1,(origin w).2.1] at ht
  have ha := to_zero.mul ((hu.tendsto 0).comp to_zero)
  have hb := to_zero.mul ((hh.tendsto 0).comp to_zero)
  rw [zero_mul] at ha hb
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ha.eventually_lt_const zero_lt_one,
    hb.eventually_lt_const zero_lt_one] with p hp h₁ h₂
  have hp' : 0 < p := hp
  simp only [Function.comp_apply, (origin w).2.2,separation w hp' h₁ h₂]
  have hs := Real.sq_sqrt hp'.le
  have hs' := Real.sqrt_pos_of_pos hp'
  field_simp
  linear_combination (smoothPart w p * 8 - 3 * ↑w) * hs

theorem log_error {y : ℝ} (hy : 0 < y) :
    0 ≤ -Real.log y - (1-y) ∧ -Real.log y - (1-y) ≤ (1-y)^2/y := by
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at hl
  constructor
  · linarith [Real.log_le_sub_one_of_pos hy]
  · calc
      _ ≤ (y⁻¹-1) - (1-y) := sub_le_sub hl le_rfl
      _ = _ := by field_simp

theorem log_negligible (w : ℕ) :
    Tendsto (fun p => (-Real.log (idealEta w p) - (1-idealEta w p))/(p*Real.sqrt p))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (idealEta w) := by unfold idealEta endpoint affinity; fun_prop
  have he := (hc.tendsto 0).comp to_zero
  rw [show idealEta w 0 = 1 by norm_num [idealEta,affinity,endpoint]] at he
  have ht := (((eta_slope w).pow 2).mul sqrt_zero).div he (by norm_num)
  rw [mul_zero,zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,he.eventually_const_lt zero_lt_one] with p hp hy
    exact div_nonneg (log_error hy).1 (mul_nonneg (le_of_lt hp) (Real.sqrt_nonneg _))
  · filter_upwards [self_mem_nhdsWithin,he.eventually_const_lt zero_lt_one] with p hp hy
    have h : 0 < p := hp
    have e : 0 < idealEta w p := hy
    have hs := Real.sqrt_pos_of_pos h
    refine le_trans (div_le_div_of_nonneg_right (log_error e).2 (by positivity : 0 ≤ p*Real.sqrt p))
      (le_of_eq ?_)
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
    rw [Real.sq_sqrt h.le]

theorem log_coefficient (w : ℕ) :
    Tendsto (fun p : ℝ => (-Real.log (idealEta w p) - 3*w/8*p)/p^((3:ℝ)/2))
      (𝓝[>] 0) (𝓝 (-coeff w)) := by
  have ht := (log_negligible w).add (next_term w)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one,
    ← Real.sqrt_eq_rpow,← add_div]
  ring

theorem log_remainder (w : ℕ) :
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun p : ℝ => -Real.log (idealEta w p) - 3*w/8*p) (fun p => p^((3:ℝ)/2)) := by
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ (log_coefficient w)
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact fun h => False.elim ((Real.rpow_pos_of_pos hp _).ne' h)

/-- Explicit second-order bound for the logarithm in the crossover calculation. -/
theorem ratio_quadratic (K : ℕ) {p : ℝ} (hp : 0 < p)
    (hs : p ≤ 1/(2*((K:ℝ)+1))) :
    0 ≤ Real.log ((1-K*p)/(1-K*p-p/4)) - p/4 ∧
    Real.log ((1-K*p)/(1-K*p-p/4)) - p/4 ≤ ((K:ℝ)+1)*p^2 := by
  have hk : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have ht := (le_div_iff₀ (by positivity : 0 < 2*((K:ℝ)+1))).mp hs
  have ha : 1 / 2 ≤ 1-K*p-p/4 := by linarith
  have h : 0 < 1-K*p := by linarith
  have a : 0 < 1-K*p-p/4 := by linarith
  have hq := div_pos h a
  constructor
  · have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv, inv_div] at hl
    have hc : (1-K*p-p/4)/(1-K*p) ≤ 1-p/4 := by
      rw [div_le_iff₀ h]
      nlinarith [mul_nonneg hk (sq_nonneg p)]
    linarith
  · have hu := Real.log_le_sub_one_of_pos hq
    have hc : (1-K*p)/(1-K*p-p/4) ≤ ((K:ℝ)+1)*p^2+p/4+1 := by
      rw [div_le_iff₀ a]
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ ((K:ℝ)+1)*p^2 by positivity),
        mul_nonneg hk (sq_nonneg p)]
    linarith

theorem ratio_remainder (K : ℕ) :
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun p : ℝ => Real.log ((1-K*p)/(1-K*p-p/4)) - p/4) (fun p => p^2) := by
  refine Asymptotics.IsBigO.of_bound ((K:ℝ)+1) ?_
  filter_upwards [self_mem_nhdsWithin,to_zero.eventually_lt_const
    (by positivity : 0 < 1/(2*((K:ℝ)+1)))] with p hp hs
  have h := ratio_quadratic K hp hs.le
  rw [Real.norm_of_nonneg h.1,Real.norm_of_nonneg (sq_nonneg p)]
  exact h.2

end Expansion
end
end RenewalQEC.Distance
