import RenewalQEC.MethodsFisher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # B.2. Exact covariance and the local efficiency formula

The inverse information is a map from linear forms to directions.
Evaluating it on a margin differential gives the local variance in
the manuscript, without requiring numerical differencing.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


abbrev Covector := Param →ₗ[ℝ] ℝ

def gradient (b : Bool) (y : Record) : Covector :=
  (fderiv ℝ (fun x => Real.log (cells x y)) (center b)).toLinearMap

def influence (b : Bool) (y : Record) : Param := solve b (gradient b y)

theorem cell_deriv (b : Bool) (y : Record) (v : Param) :
    fderiv ℝ (fun x => cells x y) (center b) v = J b v y := by
  have h : DifferentiableAt ℝ cells (center b) :=
    differentiableAt_pi.mpr fun z => (smooth_cell z).differentiable (by norm_num) _
  rw [fderiv_apply h]; rfl

theorem score_value (b : Bool) (y : Record) (v : Param) :
    gradient b y v = J b v y / cells (center b) y := by
  have h := ((smooth_cell y).differentiable (by norm_num) (center b)).hasFDerivAt
  unfold gradient
  rw [(h.log (positive b y).ne').fderiv]
  simp only [ContinuousLinearMap.coe_coe,ContinuousLinearMap.smul_apply,smul_eq_mul,
    cell_deriv,div_eq_inv_mul]

theorem zero_mean (b : Bool) (v : Param) :
    ∑ y, cells (center b) y * gradient b y v = 0 := by
  have hd := fderiv_fun_sum (𝕜 := ℝ) (u := Finset.univ) (x := center b)
    (A := fun y x => cells x y) (fun y _ => (smooth_cell y).differentiable (by norm_num) _)
  simp only [normalized,fderiv_const_apply] at hd
  have h := DFunLike.congr_fun hd.symm v
  rw [ContinuousLinearMap.sum_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h
  rw [score_value,cell_deriv,mul_div_cancel₀ _ (positive b y).ne']

theorem information (b : Bool) (u v : Param) :
    ∑ y, cells (center b) y * gradient b y u * gradient b y v = info b u v := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [score_value,score_value,mul_div_cancel₀ _ (positive b y).ne',mul_div_assoc]

theorem reciprocity (b : Bool) (f : Covector) (y : Record) :
    f (influence b y) = gradient b y (solve b f) := by
  calc
    _ = info b (solve b f) (influence b y) := (solve_eq b _ _).symm
    _ = info b (influence b y) (solve b f) := (exactMetric b).symm _ _
    _ = _ := solve_eq b _ _

theorem centered (b : Bool) (f : Covector) :
    ∑ y, cells (center b) y * f (influence b y) = 0 := by
  simp_rw [reciprocity]; exact zero_mean b _

theorem inverse_covariance (b : Bool) (f g : Covector) :
    ∑ y, cells (center b) y * f (influence b y) * g (influence b y) = f (solve b g) := by
  simp_rw [reciprocity]
  rw [information,solve_eq]

theorem local_variance (b : Bool) (G : Param → ℝ) :
    let d := (fderiv ℝ G (center b)).toLinearMap
    ∑ y, cells (center b) y * (d (influence b y))^2 = d (solve b d) := by
  intro d
  simp only [sq,← mul_assoc]
  exact inverse_covariance b _ _

end Fit
end
end RenewalQEC.Methods
