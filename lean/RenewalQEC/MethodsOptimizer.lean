import RenewalQEC.MethodsLocalize

/-! # B.2. Attainment and uniform approximation of the global fit

Once the empirical frequencies are strictly positive, parameters with a
zero probability have zero likelihood. We therefore optimize on admissible
parameters only. Their set need not be closed.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


theorem rescaled_half (b : Bool) {s : ℝ} (hs : 0 < s) (u : Param) :
    center b + s • u ∈ half ↔ u ∈ half := by
  change 0 ≤ (center b + s • u) 1 ↔ 0 ≤ u 1
  rw [Pi.add_apply,show center b 1 = 0 by rfl,zero_add,Pi.smul_apply,smul_eq_mul,
    mul_nonneg_iff_of_pos_left hs]

theorem local_region (b : Bool) {K : Set Param} (hc : IsCompact K) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ K, admissible (center b + s • u) ↔ u ∈ half := by
  filter_upwards [shrink b hc (near_ok b),self_mem_nhdsWithin] with s h hs
  intro u hu
  rw [admissible,(h u hu).1,and_iff_left (h u hu).2,rescaled_half b hs]

theorem attained (b : Bool) (M : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Table, ‖w‖ ≤ M → ∃ a, optimal b (frequencies b s w) a := by
  obtain ⟨C,hC⟩ := bounded b M
  have hc := isCompact_closedBall (0:Param) (max 0 C)
  have hk := hc.inter_right (show IsClosed half from
    isClosed_le continuous_const (continuous_apply 1))
  filter_upwards [hC,local_region b hc,self_mem_nhdsWithin] with s h hr hs
  intro w hw
  let P := frequencies b s w
  let f := fun u : Param => center b + s • u
  have hz : (0:Param) ∈ Metric.closedBall 0 (max 0 C) ∩ half :=
    ⟨Metric.mem_closedBall_self (le_max_left _ _),show (0:ℝ) ≤ 0 from le_rfl⟩
  have hok (u) (hu : u ∈ Metric.closedBall 0 (max 0 C) ∩ half) : admissible (f u) :=
    (hr u hu.1).mpr hu.2
  have ht : ContinuousOn (fun u => contrast b P (f u)) (Metric.closedBall 0 (max 0 C) ∩ half) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold contrast
    refine continuousAt_const.mul ?_
    refine tendsto_finsetSum _ (fun y _ => tendsto_const_nhds.mul ?_)
    have hq : Continuous (fun u => cells (f u) y / cells (center b) y) :=
      ((smooth_cell y).continuous.comp (show Continuous f by unfold f; fun_prop)).div_const _
    exact (hq.tendsto x).log (div_pos ((hok x hx).2 y) (positive b y)).ne'
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn ⟨0,hz⟩ ht
  refine ⟨f u,hok u hu,fun a ha => ?_⟩
  rcases le_total 0 (contrast b P a) with hp|hp
  · refine le_trans (hmin hz) ?_
    simp only [f,smul_zero,add_zero,at_center]
    exact hp
  · have hb := Metric.closedBall_subset_closedBall (le_max_right 0 C) (h w hw a ha hp)
    have hd := (hr _ hb).mp (by rwa [unscale b hs])
    have he : contrast b P (f u) ≤ contrast b P (f (scaled b s a)) := hmin ⟨hb,hd⟩
    rwa [show f (scaled b s a) = a from unscale b hs a] at he

theorem optimal_close (b : Bool) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Table, ‖w‖ ≤ M → ∀ a, optimal b (frequencies b s w) a →
      ‖scaled b s a - projected b w‖ < ε := by
  let I := exactMetric b
  have hI := I.positive
  obtain ⟨C,hC⟩ := bounded b M
  have hwc := isCompact_closedBall (0:Table) M
  have hk := (isCompact_closedBall (0:Param) C).union (hwc.image (continuous_projected b))
  filter_upwards [hC, local_region b hk, self_mem_nhdsWithin,
    uniform_expansion b (hwc.prod hk) (show 0 < I.lower * ε^2/2 by positivity)]
    with s hc hr hs h
  intro w hw a ha
  let x := scaled b s a
  let z := location b w
  have hw' : w ∈ Metric.closedBall 0 M := by rwa [Metric.mem_closedBall,dist_zero_right]
  have hx := hc w hw a ha.1 ((ha.2 _ (center_ok b)).trans (at_center b _).le)
  have hp : projected b w ∈ projected b '' Metric.closedBall 0 M := ⟨w,hw',rfl⟩
  have hh : x ∈ half := (hr _ (Or.inl hx)).mp (by rw [unscale b hs]; exact ha.1)
  have hf : localCost b s w x ≤ localCost b s w (projected b w) := by
    unfold localCost x
    rw [unscale b hs]
    exact div_le_div_of_nonneg_right (ha.2 _ ((hr _ (Or.inr hp)).mpr (I.in_half z))) (sq_nonneg _)
  have h₁ := h (w,x) ⟨hw',Or.inl hx⟩
  have h₂ := h (w,projected b w) ⟨hw',Or.inr hp⟩
  have he : I.lower * ‖x - projected b w‖^2 ≤ limitCost b w x - limitCost b w (projected b w) := by
    unfold limitCost
    rw [sub_sub_sub_cancel_right]
    exact I.separation z x hh
  by_contra! hn
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hn 2) hI.le
  change I.lower * ε^2 ≤ I.lower * ‖x - projected b w‖^2 at hu
  linarith only [hu,he,hf,(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]

end Fit
end
end RenewalQEC.Methods
