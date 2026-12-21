import RenewalQEC.MethodsProjection
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # B.2. Probability mass on the boundary

The projected limit has an atom even if the original coordinate is
absolutely continuous. A separate result transfers the atom probability
to exact active-set probabilities under a sign characterization.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

open MeasureTheory ProbabilityTheory
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem gaussian_half {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Iic 0) = 1/2 := by
  let G := gaussianReal 0 v
  haveI : NoAtoms G := noAtoms_gaussianReal hv
  have hr : G.map (fun x => -x) = G := by simp [G,gaussianReal_map_neg]
  have he : G (Set.Ioi 0) = G (Set.Iic 0) := by
    calc
      _ = G ((fun x => -x) ⁻¹' Set.Iio 0) := by congr 1; ext; simp
      _ = (G.map (fun x => -x)) (Set.Iio 0) :=
        (Measure.map_apply (by fun_prop) measurableSet_Iio).symm
      _ = _ := by rw [hr]; exact measure_congr Iio_ae_eq_Iic
  have h := measureReal_add_measureReal_compl (μ := G) (measurableSet_Iic (a := (0:ℝ)))
  rw [Set.compl_Iic,probReal_univ,show G.real (Set.Ioi 0) = G.real (Set.Iic 0) from
    congrArg ENNReal.toReal he] at h
  change G.real (Set.Iic 0) = _
  linarith

omit [IsProbabilityMeasure ν] in
theorem projected_atom (I : MetricData) {Z : Ω' → Param} {v : ℝ≥0} (hv : v ≠ 0)
    (hZ : HasLaw (fun ω => Z ω 1) (gaussianReal 0 v) ν) :
    ν.real {ω | I.project (Z ω) 1 = 0} = 1/2 := by
  rw [← gaussian_half hv]
  have he : {ω | I.project (Z ω) 1 = 0} = (fun ω => Z ω 1) ⁻¹' Set.Iic 0 := by
    ext; exact I.project_zero _
  unfold Measure.real
  rw [he,← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic,hZ.map_eq]

/-- An active constraint is detected by the sign of a scalar statistic.
Weak convergence of the fitted vector alone would not imply this conclusion. -/
theorem active_limit {T : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hZ : HasLaw Z (gaussianReal 0 v) ν)
    (ht : TendstoInDistribution T atTop Z (fun _ => μ) ν)
    (A : ℕ → Set Ω) (hs : ∀ᶠ n in atTop, A n =ᵐ[μ] {ω | T n ω ≤ 0}) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 (1/2)) := by
  haveI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal hv
  have hz : ν.map Z (frontier (Set.Iic (0:ℝ))) = 0 := by
    rw [hZ.map_eq,frontier_Iic]
    exact measure_singleton _
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto
    (E := Set.Iic 0) hz
  change Tendsto (fun n => μ.map (T n) (Set.Iic 0)) atTop (𝓝 (ν.map Z (Set.Iic 0))) at h
  rw [hZ.map_eq] at h
  rw [← gaussian_half hv]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp h).congr' ?_
  filter_upwards [hs] with n hn
  change (μ.map (T n) (Set.Iic 0)).toReal = (μ (A n)).toReal
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) measurableSet_Iic,
    measure_congr hn]
  rfl

end Fit
end
end RenewalQEC.Methods
