import RenewalQEC.MethodsActive

/-! # B.2. Asymptotic frequency of exact zero return estimates

Adapt the scalar score only where its sign disagrees with the fitted
active constraint or it is close to zero. The change vanishes in
probability, while the modified sign event is exactly the boundary hit.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

open MeasureTheory ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {b : Bool} {R : ℕ → Ω → Record}

def test (b : Bool) (R : ℕ → Ω → Record) (n : ℕ) :=
  immediate ∘ score (fun i => vector b ∘ R i) n

def signed (g : Table → Param) (b : Bool) (R : ℕ → Ω → Record) (n : ℕ) (ω : Ω) :=
  if g (observed R n ω) 1 = 0 then min 0 (test b R n ω) else max (step n) (test b R n ω)

theorem Shots.sign_approx (hs : Shots μ b R) {g : Table → Param} (hg : selects g) :
    TendstoInMeasure μ (signed g b R - test b R) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε he
  have hp : 0 < ε/2 := by positivity
  refine hs.transfer _ fun M _ => ?_
  filter_upwards [step_limit.eventually (attained b M),step_limit.eventually (sign_control b M hp),
    (step_limit.mono_right nhdsWithin_le_nhds).eventually_lt_const hp,eventually_gt_atTop 0]
    with n ha hc ht hn
  intro ω hw
  obtain ⟨a,h⟩ := ha _ hw
  have hu := hc _ hw _ ((optimal_iff b _ _).mpr (hg _ ⟨a,(optimal_iff b _ _).mp h⟩))
  rw [← observed_eq b R hn,fluctuation_score] at hu
  change (g (observed R n ω) 1 = 0 → test b R n ω < ε / 2) ∧
    (g (observed R n ω) 1 ≠ 0 → -(ε / 2) < test b R n ω) at hu
  simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,Real.norm_eq_abs,not_le,signed]
  split
  · rename_i hz
    rcases le_total 0 (test b R n ω) with h|h
    · rw [min_eq_left h,zero_sub,abs_neg,abs_of_nonneg h]
      linarith only [hu.1 hz,he]
    · simpa only [min_eq_right h,sub_self,abs_zero] using he
  · rename_i hz
    rcases le_total (step n) (test b R n ω) with h|h
    · simpa only [max_eq_right h,sub_self,abs_zero] using he
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hu.2 hz,ht]

theorem Shots.hit_limit (hs : Shots μ b R) {g : Table → Param} (hg : selects g) :
    Tendsto (fun n => μ.real {ω | g (observed R n ω) 1 = 0}) atTop (𝓝 (1/2)) := by
  have ht : TendstoInDistribution (test b R) atTop (immediate ∘ gaussian b)
      (fun _ => μ) (normals b) := hs.clt.continuous_comp immediate.continuous
  have hm (n) : AEMeasurable (signed g b R n) μ := by
    have h := ht.forall_aemeasurable n
    have ha := (measurable_pi_apply 1).comp_aemeasurable (hs.measurable_fit g n)
    have hf : Measurable (fun p : ℝ × ℝ =>
        if p.1 = 0 then min 0 p.2 else max (step n) p.2) := by
      apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) <;> fun_prop
    exact hf.comp_aemeasurable (ha.prodMk h)
  have hl := tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht (hs.sign_approx hg) hm
  refine active_limit (Real.toNNReal_pos.mpr (positive_variance b)).ne'
    (gaussian_law b immediate) hl _ ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  change (g (observed R n ω) 1 = 0) = (signed g b R n ω ≤ 0)
  unfold signed
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h,not_le.mpr (step_pos hn)]

end Fit
end
end RenewalQEC.Methods
