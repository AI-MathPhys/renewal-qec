import RenewalQEC.MethodsConstrained
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # B.2. The efficient score at an interior maximizer

Subtract the differential of the total mass before dividing by the
local scale. The resulting expansion only needs first derivatives of
the probability map and their continuity.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

variable {ι : Type} {l : Filter ι} {t : ι → ℝ} {x : ι → Param} {v : Param}


def slope (a : Param) (y : Record) (u : Param) :=
  fderiv ℝ (fun x => cells x y) a u / cells a y

def residual (P : Table) (a u : Param) :=
  ∑ y, (P y - cells a y) * slope a y u

set_option maxRecDepth 4096 in
theorem interior_score (P : Table) (a : Param) (ha : maximizes P a)
    (ho : ∀ᶠ x in 𝓝 a, admissible x) (u : Param) : residual P a u = 0 := by
  have hm : IsLocalMax (logLik P) a := ho.mono fun x hx => ha.2 x hx
  have hd (y) := ((smooth_cell y).differentiable (by norm_num) a).hasFDerivAt
  have hf := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun y x => P y * Real.log (cells x y))
    (fun y _ => ((hd y).log (ha.1.2 y).ne').const_mul _)
  have hg := DFunLike.congr_fun (hf.fderiv.symm.trans hm.fderiv_eq_zero) u
  have hn := fderiv_fun_sum (𝕜 := ℝ) (u := Finset.univ) (x := a)
    (A := fun y x => cells x y) (fun y _ => (hd y).differentiableAt)
  simp only [normalized,fderiv_const_apply] at hn
  have ht := DFunLike.congr_fun hn.symm u
  rw [ContinuousLinearMap.sum_apply] at hg ht
  have he := congrArg₂ (· - ·) hg ht
  simp only [sub_self,← Finset.sum_sub_distrib,ContinuousLinearMap.zero_apply] at he
  unfold residual
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) he
  simp only [slope,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have h := ha.1.2 y
  field_simp

theorem slope_path (b : Bool) (y : Record) (u : Param)
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun i => slope (center b + t i • x i) y u) l (𝓝 (gradient b y u)) := by
  have he := (ht.mono_right nhdsWithin_le_nhds).smul hx
  rw [zero_smul] at he
  have ha := he.const_add (center b)
  rw [add_zero] at ha
  rw [score_value,← cell_deriv]
  have hc : Continuous (fun x => fderiv ℝ (fun a => cells a y) x u) :=
    ((smooth_cell y).continuous_fderiv_apply (by norm_num)).comp
      (show Continuous (fun x : Param => (x,u)) by fun_prop)
  exact ((hc.tendsto _).comp ha).div (((smooth_cell y).continuous.tendsto _).comp ha) (positive b y).ne'


theorem residual_path (b : Bool) {w : ι → Table} {W : Table}
    (ht : Tendsto t l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 W)) (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun i => residual (frequencies b (t i) (w i)) (center b + t i • x i)
      (exactMetric b).normal / t i) l (𝓝 (location b W 1 - v 1)) := by
  let n := (exactMetric b).normal
  have h (y : Record) : Tendsto (fun i => (frequencies b (t i) (w i) y -
      cells (center b + t i • x i) y) * slope (center b + t i • x i) y n / t i)
      l (𝓝 ((W y - J b v y) * gradient b y n)) := by
    have hd := derivative_path _ _ ((smooth_cell y).differentiable (by norm_num) (center b)) ht hx
    rw [cell_deriv] at hd
    have he := ((((continuous_apply y).tendsto W).comp hw).sub hd).mul (slope_path b y n ht hx)
    refine he.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    change 0 < t i at hi
    simp only [frequencies,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    field_simp
    ring
  have he : (∑ y, (W y - J b v y) * gradient b y n) = location b W 1 - v 1 := by
    have heq (u) : info b u n = u 1 :=
      ((exactMetric b).symm u n).trans ((exactMetric b).dual u)
    simp only [sub_mul,Finset.sum_sub_distrib,← pairing b W,heq]
    have he' : (∑ y, J b v y * gradient b y n) = v 1 := by
      rw [← heq v,← information]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [score_value b y v,mul_div_cancel₀ _ (positive b y).ne']
    rw [he']
  rw [← he]
  simp only [residual,Finset.sum_div]
  exact tendsto_finsetSum _ fun y _ => h y

end Fit
end
end RenewalQEC.Methods
