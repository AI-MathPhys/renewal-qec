import RenewalQEC.MethodsGaussian

/-! # B.2. The constrained maximum likelihood limit at both boundary laws

Only iid records drawn from the specified full three-round experiment
are required. The limiting vector is constructed on a separate product
probability space. No asymptotic assumption on the fit is used.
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

theorem Shots.clt (hs : Shots μ b R) :
    TendstoInDistribution (score (fun i => vector b ∘ R i)) atTop (gaussian b)
      (fun _ => μ) (normals b) := by
  have hv : Measurable (vector b) := measurable_of_finite _
  refine score_clt _ _ (hs.indep.comp (fun _ => vector b) (fun _ => hv))
    (fun i => (hs.same i).comp hv) hs.moment hs.mean
    (gaussian_cont b).measurable.aemeasurable (fun f => ?_)
  simpa only [Function.comp_def,hs.var] using gaussian_law b f

def limitFit (b : Bool) := (exactMetric b).project ∘ coords ∘ gaussian b

theorem gaussian_atom (I : MetricData) (ν : Measure Table) (G : Table → Space)
    (v : ℝ≥0) (hv : v ≠ 0) (h : HasLaw (immediate ∘ G) (gaussianReal 0 v) ν) :
    ν.real {ω | (I.project ∘ coords ∘ G) ω 1 = 0} = 1/2 :=
  projected_atom I (Z := coords ∘ G) hv h

theorem half_mass (b : Bool) : (normals b).real {ω | limitFit b ω 1 = 0} = 1/2 := by
  unfold limitFit
  exact gaussian_atom _ _ _ _ (Real.toNNReal_pos.mpr (positive_variance b)).ne'
    (gaussian_law b immediate)

theorem Shots.constrained (hs : Shots μ b R) {g : Table → Param} (hg : selects g) :
    TendstoInDistribution (estimate g b R) atTop (limitFit b) (fun _ => μ) (normals b) := by
  have ht := hs.clt.continuous_comp (show Continuous coords from PiLp.continuous_ofLp 2 _)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (ht.continuous_comp (exactMetric b).continuous) (hs.approximation hg) (fun n => ?_)
  exact aemeasurable_const.smul ((hs.measurable_fit g n).sub aemeasurable_const)

theorem Shots.boundary_mle (hs : Shots μ b R) :
    Tendsto (fun n => μ.real {ω | ¬ (full (observed R n ω) ∧
      maximizes (observed R n ω) (mle (observed R n ω)))}) atTop (𝓝 0) ∧
    TendstoInDistribution (estimate mle b R) atTop (limitFit b) (fun _ => μ) (normals b) ∧
    (normals b).real {ω | limitFit b ω 1 = 0} = 1/2 := by
  refine ⟨hs.attainment.congr' ?_,hs.constrained mle_selects,half_mass b⟩
  refine Eventually.of_forall fun n => congrArg μ.real (Set.ext fun ω => ?_)
  simp only [Set.mem_setOf_eq]
  exact not_congr (and_congr_right fun _ =>
    ⟨mle_selects _,fun h => ⟨_,h⟩⟩)

end Fit
end
end RenewalQEC.Methods
