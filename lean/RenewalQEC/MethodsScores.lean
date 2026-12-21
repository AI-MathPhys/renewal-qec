import RenewalQEC.MethodsInfluence
import RenewalQEC.MethodsScoreCLT
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # B.2. From the exact observed probabilities to the five-dimensional score law -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

open MeasureTheory ProbabilityTheory
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def vector (b : Bool) (y : Record) : Space := WithLp.toLp 2 (influence b y)
def pull (f : Space →L[ℝ] ℝ) : Covector :=
  f.toLinearMap.comp (WithLp.linearEquiv 2 ℝ Param).symm.toLinearMap
def varianceForm (b : Bool) (f : Space →L[ℝ] ℝ) :=
  pull f (solve b (pull f))

structure Shots (μ : Measure Ω) (b : Bool) (R : ℕ → Ω → Record) : Prop where
  indep : iIndepFun R μ
  same : ∀ i, IdentDistrib (R i) (R 0) μ μ
  law : ∀ y, (μ.map (R 0)).real {y} = cells (center b) y

variable {b : Bool} {R : ℕ → Ω → Record}

theorem Shots.integral (hs : Shots μ b R) (f : Record → ℝ) :
    (∫ ω, f (R 0 ω) ∂μ) = ∑ y, cells (center b) y * f y := by
  have h := (hs.same 0).aemeasurable_fst
  haveI := Measure.isProbabilityMeasure_map h
  rw [← integral_map h (measurable_of_finite f).aestronglyMeasurable]
  rw [integral_fintype (by simp)]
  simp_rw [hs.law,smul_eq_mul]

theorem Shots.mean (hs : Shots μ b R) (f : Space →L[ℝ] ℝ) :
    (∫ ω, f (vector b (R 0 ω)) ∂μ) = 0 :=
  (hs.integral (fun y => f (vector b y))).trans (centered b (pull f))

theorem Shots.moment (hs : Shots μ b R) (f : Space →L[ℝ] ℝ) :
    MemLp (fun ω => f (vector b (R 0 ω))) 2 μ := by
  let g := fun y => f (vector b y)
  have he := (measurable_of_finite g).comp_aemeasurable (hs.same 0).aemeasurable_fst
  refine MemLp.of_bound he.aestronglyMeasurable (∑ y, ‖g y‖) ?_
  exact Eventually.of_forall fun ω =>
    Finset.single_le_sum (fun y _ => norm_nonneg (g y)) (Finset.mem_univ (R 0 ω))

theorem Shots.var (hs : Shots μ b R) (f : Space →L[ℝ] ℝ) :
    variance (fun ω => f (vector b (R 0 ω))) μ = varianceForm b f := by
  rw [variance_eq_integral (hs.moment f).aemeasurable,hs.mean f]
  simp only [sub_zero]
  rw [hs.integral (fun y => f (vector b y)^2)]
  simp only [sq,← mul_assoc]
  exact inverse_covariance b (pull f) (pull f)

theorem positive_variance (b : Bool) : 0 < varianceForm b immediate :=
  (exactMetric b).normal_positive

theorem three_round_fit (hs : Shots μ b R) (G : Ω' → Space)
    (hg : AEMeasurable G ν)
    (ht : ∀ f : Space →L[ℝ] ℝ, HasLaw (f ∘ G)
      (gaussianReal 0 (varianceForm b f).toNNReal) ν)
    (est : ℕ → Ω → Param) (L : ℕ → Ω → Param → ℝ) (c e : ℕ → Ω → ℝ)
    (he : TendstoInMeasure μ e atTop 0) :
    let I := exactMetric b
    let X := fun n ω => Real.sqrt (n:ℕ) • (est n ω - center b)
    let Z := score (fun n => vector b ∘ R n)
    (∀ n, AEMeasurable (X n) μ) →
    Tendsto (fun n => μ.real {ω | ¬ LocalFit I (coords (Z n ω)) (X n ω)
      (L n ω) (c n ω) (e n ω)}) atTop (𝓝 0) →
    TendstoInDistribution X atTop (I.project ∘ coords ∘ G) (fun _ => μ) ν ∧
      ν.real {ω | I.project (coords (G ω)) 1 = 0} = 1/2 := by
  have hv : Measurable (vector b) := measurable_of_finite _
  refine iid_fit (exactMetric b) (fun n => vector b ∘ R n) G
    (hs.indep.comp (fun _ => vector b) (fun _ => hv))
    (fun i => (hs.same i).comp hv) hs.moment hs.mean hg ?_ ?_ b est L c e he
  · intro f
    simpa only [Function.comp_def,hs.var] using ht f
  · simp only [Function.comp_def,hs.var]
    exact ne_of_gt (Real.toNNReal_pos.mpr (positive_variance b))

end Fit
end
end RenewalQEC.Methods
