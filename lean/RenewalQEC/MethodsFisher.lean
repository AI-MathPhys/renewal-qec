import RenewalQEC.MethodsSupport
import RenewalQEC.MethodsProjection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # B.2. Nonsingularity of the exact five-parameter Fisher information

Every record is positive and the differential is injective. The compact
unit sphere therefore supplies a uniform lower bound on the information
quadratic form. Inverting the form gives the required projection normal.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


def J (b : Bool) := fderiv ℝ cells (center b)

def info (b : Bool) (u v : Param) :=
  ∑ y, J b u y * J b v y / cells (center b) y

theorem definite (b : Bool) {v : Param} (hv : v ≠ 0) : 0 < info b v v := by
  have h : J b v ≠ 0 := fun he => hv (injective_derivative b (he.trans (map_zero (J b)).symm))
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  change J b v y ≠ 0 at hy
  exact Finset.sum_pos' (fun z _ => div_nonneg (mul_self_nonneg _) (positive b z).le)
    ⟨y,Finset.mem_univ _,div_pos (mul_self_pos.mpr hy) (positive b y)⟩

def fisher (b : Bool) : Param →ₗ[ℝ] Param →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (info b)
    (by intros; simp [info,add_mul,add_div,Finset.sum_add_distrib])
    (by intros; simp [info,Finset.mul_sum,mul_assoc,mul_div_assoc])
    (by intros; simp [info,mul_add,add_div,Finset.sum_add_distrib])
    (by intros; simp [info,Finset.mul_sum,mul_left_comm,mul_div_assoc])

theorem invertible (b : Bool) : Function.Bijective (fisher b) := by
  have hi : Function.Injective (fisher b) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    by_contra hn
    have hp : 0 < fisher b x x := definite b hn
    rw [hx] at hp
    exact (lt_irrefl (0:ℝ)) hp
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap,Module.finrank_self,mul_one])).mp hi⟩

def solve (b : Bool) := (LinearEquiv.ofBijective (fisher b) (invertible b)).symm

theorem solve_eq (b : Bool) (w : Param →ₗ[ℝ] ℝ) (x : Param) :
    info b (solve b w) x = w x :=
  DFunLike.congr_fun ((LinearEquiv.ofBijective (fisher b) (invertible b)).apply_symm_apply w) x

theorem uniform (b : Bool) : ∃ a > 0, ∀ x : Param, a*‖x‖^2 ≤ info b x x := by
  have hc : Continuous (fun x => info b x x) := by unfold info; fun_prop
  have hne : (Metric.sphere (0:Param) 1).Nonempty := by
    exact ⟨fun _ => 1,by simp⟩
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere (0:Param) 1).exists_isMinOn hne hc.continuousOn
  have hn : x ≠ 0 := by intro he; simp [he] at hx
  refine ⟨info b x x,definite b hn,fun y => ?_⟩
  by_cases hy : y = 0
  · simp [hy,info]
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hs : ‖y‖⁻¹ • y ∈ Metric.sphere (0:Param) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have ht : fisher b x x ≤ fisher b (‖y‖⁻¹ • y) (‖y‖⁻¹ • y) := hmin hs
  rw [map_smul (fisher b),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at ht
  change fisher b x x * ‖y‖^2 ≤ fisher b y y
  field_simp at ht
  linarith

def exactMetric (b : Bool) : MetricData where
  form := fisher b
  symm x y := by
    change info b x y = info b y x
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  normal := solve b (LinearMap.proj 1)
  dual x := solve_eq b _ x
  lower := (uniform b).choose
  positive := (uniform b).choose_spec.1
  coercive := (uniform b).choose_spec.2

end Fit
end
end RenewalQEC.Methods
