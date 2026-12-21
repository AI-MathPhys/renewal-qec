import RenewalQEC.MethodsMLE

/-! # B.2. Explicit Gaussian with the exact inverse-information covariance

Apply the influence function to independent normals with variances equal
to the cell probabilities. Its mean under the true table vanishes, so the
multinomial normalization direction contributes nothing.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


open MeasureTheory ProbabilityTheory
open Complex (exp I ofReal_zero ofReal_mul ofReal_sum ofReal_pow)

def normals (b : Bool) : Measure Table :=
  Measure.pi fun y => gaussianReal 0 (cells (center b) y).toNNReal

instance probability_normals (b : Bool) : IsProbabilityMeasure (normals b) := by
  unfold normals; infer_instance

def gaussian (b : Bool) (x : Table) : Space := ∑ y, x y • vector b y

theorem gaussian_cont (b : Bool) : Continuous (gaussian b) := by unfold gaussian; fun_prop

theorem form_sum (b : Bool) (f : Space →L[ℝ] ℝ) :
    varianceForm b f = ∑ y, cells (center b) y * f (vector b y)^2 := by
  simp only [sq,← mul_assoc]
  exact (inverse_covariance b (pull f) (pull f)).symm

theorem gaussian_law (b : Bool) (f : Space →L[ℝ] ℝ) :
    HasLaw (f ∘ gaussian b) (gaussianReal 0 (varianceForm b f).toNNReal) (normals b) := by
  have hm := (f.continuous.comp (gaussian_cont b)).measurable.aemeasurable (μ := normals b)
  refine ⟨hm, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_apply_real,integral_map hm (by fun_prop),charFun_gaussianReal]
  have he (x : Table) : exp (t * (f (gaussian b x) : ℂ) * I) =
      ∏ y, exp (((t * f (vector b y) : ℝ) : ℂ) * x y * I) := by
    rw [← Complex.exp_sum,gaussian,map_sum,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by
      rw [map_smul,smul_eq_mul,ofReal_mul,ofReal_mul]; ring
  simp only [Function.comp_apply,he,normals]
  rw [integral_fintype_prod_eq_prod (f := fun y (x : ℝ) =>
    exp (((t * f (vector b y) : ℝ) : ℂ) * x * I))]
  simp_rw [← charFun_apply_real,charFun_gaussianReal]
  have hv : 0 ≤ varianceForm b f := by
    rw [form_sum]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (positive b y).le (sq_nonneg _)
  rw [← Complex.exp_sum,Real.coe_toNNReal _ hv,form_sum,ofReal_sum,ofReal_zero,
    mul_zero,zero_mul,zero_sub,Finset.sum_mul,Finset.sum_div,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.coe_toNNReal _ (positive b y).le,ofReal_mul,ofReal_mul,ofReal_pow]
  ring

end Fit
end
end RenewalQEC.Methods
