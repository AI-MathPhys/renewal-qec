import RenewalQEC.MethodsBoundaryLaw

/-! # B.2. Transfer from a local quadratic approximation to a projected limit

The assumptions distinguish the limiting score law, local fit, and
quadratic errors. All approximation and feasibility conditions need only
hold on events whose probabilities tend to one.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

open MeasureTheory ProbabilityTheory
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def LocalFit (I : MetricData) (z x : Param) (L : Param → ℝ) (c e : ℝ) : Prop :=
  x ∈ half ∧ L x ≤ L (I.project z) ∧
    |L x - (I.quad z x + c)| ≤ e ∧
    |L (I.project z) - (I.quad z (I.project z) + c)| ≤ e

theorem close (I : MetricData) (X Z : ℕ → Ω → Param)
    (L : ℕ → Ω → Param → ℝ) (c e : ℕ → Ω → ℝ)
    (he : TendstoInMeasure μ e atTop 0)
    (hf : Tendsto (fun n => μ.real {ω | ¬ LocalFit I (Z n ω) (X n ω) (L n ω) (c n ω) (e n ω)})
      atTop (𝓝 0)) :
    TendstoInMeasure μ (X - fun n => I.project ∘ Z n) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at he ⊢
  intro ε hε
  have hp := I.positive
  have ht := hf.add (he (I.lower * ε^2 / 2) (by positivity))
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  refine Eventually.of_forall fun n => le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hω
  simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,Function.comp_apply] at hω
  change ε ≤ ‖X n ω - I.project (Z n ω)‖ at hω
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨hx,ho,ha,hb⟩ := not_not.mp (show ¬ ¬ LocalFit I (Z n ω) (X n ω) (L n ω)
    (c n ω) (e n ω) from h)
  have hu := I.stability _ _ hx _ _ _ ho ha hb
  change I.lower * ε^2 / 2 ≤ ‖e n ω - (0 : ℝ)‖
  rw [sub_zero,Real.norm_eq_abs]
  linarith only [hu, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hω 2) hp.le,
    le_abs_self (e n ω)]

/-- Here X is the centered, root-N scaled constrained fit, Z the
unconstrained center of the local quadratic, and G its weak limit. -/
theorem fit_limit (I : MetricData) (X Z : ℕ → Ω → Param) (G : Ω' → Param)
    (L : ℕ → Ω → Param → ℝ) (c e : ℕ → Ω → ℝ)
    (hx : ∀ n, AEMeasurable (X n) μ)
    (hz : TendstoInDistribution Z atTop G (fun _ => μ) ν)
    (he : TendstoInMeasure μ e atTop 0)
    (hf : Tendsto (fun n => μ.real {ω | ¬ LocalFit I (Z n ω) (X n ω) (L n ω) (c n ω) (e n ω)})
      atTop (𝓝 0)) :
    TendstoInDistribution X atTop (I.project ∘ G) (fun _ => μ) ν :=
  tendstoInDistribution_of_tendstoInMeasure_sub X _ (hz.continuous_comp I.continuous)
    (close I X Z L c e he hf) hx

/-- For a strictly convex profile objective minimized on the nonnegative
half-line, increasing away from zero is equivalent to a boundary fit. -/
theorem active_iff (f : ℝ → ℝ) (x s : ℝ) (hx : 0 ≤ x)
    (hopt : ∀ t, 0 ≤ t → f x ≤ f t)
    (htan : ∀ t, 0 < t → f 0 + s*t < f t)
    (hd : HasDerivAt f s 0) : x = 0 ↔ 0 ≤ s := by
  constructor
  · rintro rfl
    have h : Tendsto (fun t => (f t - f 0)/t) (𝓝[>] 0) (𝓝 s) := by
      simpa only [zero_add,smul_eq_mul,div_eq_inv_mul] using hd.tendsto_slope_zero_right
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (sub_nonneg.mpr (hopt t (le_of_lt ht))) (le_of_lt ht)
  · intro hs
    by_contra hn
    have hp := hx.lt_of_ne (Ne.symm hn)
    linarith only [htan x hp,hopt 0 le_rfl,mul_nonneg hs hx]

end Fit
end
end RenewalQEC.Methods
