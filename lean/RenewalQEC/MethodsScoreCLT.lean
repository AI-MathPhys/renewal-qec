import RenewalQEC.MethodsFitLimit
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # B.2. Multivariate central limit theorem for the local score

Apply the scalar CLT to each linear functional and use the Lévy
continuity theorem on five-dimensional Euclidean space. The target
Gaussian vector is specified by its one-dimensional marginals.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

open MeasureTheory ProbabilityTheory
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

abbrev Space := EuclideanSpace ℝ (Fin 5)

theorem directions (X : ℕ → Ω → Space) (Z : Ω' → Space)
    (hx : ∀ n, AEMeasurable (X n) μ) (hz : AEMeasurable Z ν)
    (hc : ∀ f : Space →L[ℝ] ℝ, TendstoInDistribution (fun n => f ∘ X n)
      atTop (f ∘ Z) (fun _ => μ) ν) :
    TendstoInDistribution X atTop Z (fun _ => μ) ν := by
  refine ⟨hx,hz,ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_⟩
  let f : Space →L[ℝ] ℝ := InnerProductSpace.toDualMap ℝ Space t
  have h := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (hc f).tendsto 1
  change Tendsto (fun n => charFun (μ.map (f ∘ X n)) 1) atTop (𝓝 (charFun (ν.map (f ∘ Z)) 1)) at h
  change Tendsto (fun n => charFun (μ.map (X n)) t) atTop (𝓝 (charFun (ν.map Z) t))
  have he {α : Type} [MeasurableSpace α] {P : Measure α} {Y : α → Space}
      (hy : AEMeasurable Y P) : charFun (P.map Y) t = charFun (P.map (f ∘ Y)) 1 := by
    rw [charFun_eq_charFunDual_toDualMap,charFunDual_eq_charFun_map_one,
      AEMeasurable.map_map_of_aemeasurable f.continuous.measurable.aemeasurable hy]
  simp_rw [he hz,he (hx _)]
  exact h

def score (Y : ℕ → Ω → Space) (n : ℕ) (ω : Ω) :=
  (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, Y k ω

def GaussianTarget (μ : Measure Ω) (ν : Measure Ω') (Y : Ω → Space) (G : Ω' → Space) :=
  ∀ f : Space →L[ℝ] ℝ, HasLaw (f ∘ G)
    (gaussianReal 0 (variance (f ∘ Y) μ).toNNReal) ν

theorem score_clt (Y : ℕ → Ω → Space) (G : Ω' → Space)
    (hi : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hlp : ∀ f : Space →L[ℝ] ℝ, MemLp (f ∘ Y 0) 2 μ)
    (h0 : ∀ f : Space →L[ℝ] ℝ, (∫ ω, f (Y 0 ω) ∂μ) = 0)
    (hg : AEMeasurable G ν) (ht : GaussianTarget μ ν (Y 0) G) :
    TendstoInDistribution (score Y) atTop G (fun _ => μ) ν := by
  refine directions _ _ ?_ hg ?_
  · intro n
    have hy (k : ℕ) := (hid k).aemeasurable_fst
    unfold score
    fun_prop
  · intro f
    have hp := tendstoInDistribution_inv_sqrt_mul_sum_sub
      (X := fun i => f ∘ Y i) (ht f) (hlp f)
      (hi.comp (fun _ => f) (fun _ => f.continuous.measurable))
      (fun i => (hid i).comp f.continuous.measurable)
    simpa only [score, Function.comp_def, map_smul, map_sum, smul_eq_mul,
      h0 f,mul_zero,sub_zero] using hp

def coords : Space → Param := WithLp.ofLp

def immediate : Space →L[ℝ] ℝ := PiLp.proj 2 _ 1

/-- Local projected limit for the two renewal sources. Y is one observation's
inverse-information-weighted score. The theorem separates the iid score
conditions from the local contrast conditions on the constrained fit. -/
theorem iid_fit (I : MetricData) (Y : ℕ → Ω → Space) (G : Ω' → Space)
    (hi : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hlp : ∀ f : Space →L[ℝ] ℝ, MemLp (f ∘ Y 0) 2 μ)
    (h0 : ∀ f : Space →L[ℝ] ℝ, (∫ ω, f (Y 0 ω) ∂μ) = 0)
    (hg : AEMeasurable G ν) (ht : GaussianTarget μ ν (Y 0) G)
    (hv : (variance (immediate ∘ Y 0) μ).toNNReal ≠ 0)
    (b : Bool) (est : ℕ → Ω → Param) (L : ℕ → Ω → Param → ℝ) (c e : ℕ → Ω → ℝ)
    (he : TendstoInMeasure μ e atTop 0) :
    let X := fun n ω => Real.sqrt (n:ℕ) • (est n ω - center b)
    (∀ n, AEMeasurable (X n) μ) →
    Tendsto (fun n => μ.real {ω | ¬ LocalFit I (coords (score Y n ω)) (X n ω)
      (L n ω) (c n ω) (e n ω)}) atTop (𝓝 0) →
    TendstoInDistribution X atTop (I.project ∘ coords ∘ G) (fun _ => μ) ν ∧
      ν.real {ω | I.project (coords (G ω)) 1 = 0} = 1/2 := by
  intro X hx hf
  have h := score_clt Y G hi hid hlp h0 hg ht
  have hc : Continuous coords := PiLp.continuous_ofLp 2 _
  exact ⟨fit_limit I X _ _ L c e hx (h.continuous_comp hc) he hf,
    projected_atom I (Z := coords ∘ G) hv (ht immediate)⟩

end Fit
end
end RenewalQEC.Methods
