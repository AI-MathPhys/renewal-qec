import RenewalQEC.MethodsResidual

/-! # B.2. Exact boundary detection away from a vanishing score band -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


theorem uniform_score (b : Bool) {K : Set (Table × Param)} (hc : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p ∈ K,
      |residual (frequencies b s p.1) (center b + s • p.2) (exactMetric b).normal / s -
        (location b p.1 1 - p.2 1)| < ε := by
  refine on_compact hc _ fun p _ => ?_
  let l := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 p
  have hw : Tendsto (@Prod.snd ℝ (Table × Param)) l (𝓝 p) := tendsto_snd
  have hc' : Continuous (fun p : Table × Param => location b p.1 1 - p.2 1) := by
    have := location_cont b
    fun_prop
  have he := (residual_path b (l := l) tendsto_fst hw.fst_nhds hw.snd_nhds).sub
    ((hc'.tendsto p).comp hw)
  rw [sub_self] at he
  exact he.abs.eventually_lt_const (by rwa [abs_zero])

theorem local_side (b : Bool) : ∀ᶠ a in 𝓝 (center b), admissible a →
    (0 ≤ a 1 ∧ (a 1 ≠ 0 → ∀ᶠ z in 𝓝 a, admissible z)) := by
  filter_upwards [(near_ok b).eventually_nhds] with a h
  intro ha
  have hp : 0 ≤ a 1 := h.self_of_nhds.1.mp ha.1
  refine ⟨hp,fun hn => ?_⟩
  have ht := (continuous_apply (A := fun _ : Fin 5 => ℝ) 1).tendsto a
  filter_upwards [h,ht.eventually_const_lt (lt_of_le_of_ne hp (Ne.symm hn))] with z hz he
  exact ⟨hz.1.mpr he.le,hz.2⟩

theorem sign_control (b : Bool) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Table, ‖w‖ ≤ M → ∀ a, optimal b (frequencies b s w) a →
      (a 1 = 0 → location b w 1 < ε) ∧ (a 1 ≠ 0 → -ε < location b w 1) := by
  obtain ⟨C,hC⟩ := bounded b M
  have hk := isCompact_closedBall (0:Param) C
  filter_upwards [hC,optimal_close b M hε,shrink b hk (local_side b),self_mem_nhdsWithin,
    uniform_score b ((isCompact_closedBall (0:Table) M).prod hk) hε] with s h hc hg hs hr
  intro w hw a ha
  have hx := h w hw a ha.1 ((ha.2 _ (center_ok b)).trans (at_center b _).le)
  have hl := hg _ hx
  rw [unscale b hs] at hl
  obtain ⟨hn,ho⟩ := hl ha.1
  constructor
  · intro ha0
    have hi := lt_of_le_of_lt (norm_le_pi_norm (scaled b s a - projected b w) 1) (hc w hw a ha)
    rw [Real.norm_eq_abs,Pi.sub_apply,scaled,Pi.smul_apply,Pi.sub_apply,ha0,
      show center b 1 = 0 by rfl,sub_self,smul_zero,zero_sub,abs_neg,projected,
      MetricData.coordinate] at hi
    exact (le_max_right _ _).trans_lt ((le_abs_self _).trans_lt hi)
  · intro ha0
    have hw' : w ∈ Metric.closedBall 0 M := by rwa [Metric.mem_closedBall,dist_zero_right]
    have hi := hr (w,scaled b s a) ⟨hw',hx⟩
    have hm := (optimal_iff b _ _).mp ha
    simp only [unscale b hs,interior_score _ _ hm (ho ha0),zero_div,zero_sub,abs_neg] at hi
    have hu : 0 ≤ scaled b s a 1 := by
      change 0 < s at hs
      rw [scaled,Pi.smul_apply,Pi.sub_apply,show center b 1 = 0 by rfl,sub_zero,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs.le) hn
    linarith only [hu,(abs_lt.mp hi).1]

end Fit
end
end RenewalQEC.Methods
