import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Polynomial

/-! # Continuous interpolation of margins and derivatives from a fixed finite grid -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Polynomial
namespace Interp

variable {n : ℕ}

abbrev Values (n : ℕ) := Fin (n + 1) → ℝ

def node (i : Fin (n + 1)) : ℝ := (i.val : ℝ) / (n + 1 : ℝ)

theorem node_mem (i : Fin (n + 1)) : node i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold node
  exact ⟨by positivity,(div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    (by exact_mod_cast i.isLt.le)⟩

theorem nodes_inj : Function.Injective (@node n) := by
  intro i j h
  apply Fin.ext
  unfold node at h
  exact_mod_cast (div_left_inj' (by positivity : (n + 1 : ℝ) ≠ 0)).mp h

def basis (i : Fin (n + 1)) := Lagrange.basis Finset.univ node i

def value (c : Values n) (v : ℝ) := ∑ i, c i * (basis i).eval v

def slope (c : Values n) (v : ℝ) := ∑ i, c i * (basis i).derivative.eval v

theorem value_continuous : Continuous (fun z : Values n × ℝ => value z.1 z.2) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((basis i).continuous.comp continuous_snd)

theorem slope_continuous : Continuous (fun z : Values n × ℝ => slope z.1 z.2) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((basis i).derivative.continuous.comp continuous_snd)

theorem differentiate (c : Values n) (v : ℝ) : HasDerivAt (value c) (slope c v) v :=
  HasDerivAt.fun_sum (A := fun i t => c i * (basis i).eval t)
    fun i _ => ((basis i).hasDerivAt v).const_mul (c i)

def grid (n : ℕ) (f : ℝ → ℝ) : Values n := fun i => f (node i)

theorem reconstruct {f : ℝ → ℝ}
    (hf : ∃ W : Polynomial ℝ, W.natDegree ≤ n ∧ ∀ v, f v = W.eval v) :
    value (grid n f) = f := by
  obtain ⟨W,hw,he⟩ := hf
  have hd : W.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    apply degree_le_natDegree.trans_lt
    simp only [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hw
  have h := Lagrange.eq_interpolate (nodes_inj.injOn) hd
  funext v
  have hv := congrArg (fun T : Polynomial ℝ => T.eval v) h.symm
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] at hv
  simpa only [value,grid,basis,he] using hv

theorem convergence {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hw : ∀ j, ∃ W : Polynomial ℝ, W.natDegree ≤ n ∧ ∀ v, f j v = W.eval v)
    (ht : ∀ v ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun j => f j v) atTop (𝓝 (F v))) :
    Tendsto (fun j => grid n (f j)) atTop (𝓝 (grid n F)) ∧
      Set.EqOn (value (grid n F)) F (Set.Icc 0 1) := by
  have hg : Tendsto (fun j => grid n (f j)) atTop (𝓝 (grid n F)) :=
    tendsto_pi_nhds.mpr fun i => ht _ (node_mem i)
  refine ⟨hg,fun v hv => tendsto_nhds_unique ?_ (ht v hv)⟩
  have H := value_continuous.continuousAt.tendsto.comp
    (hg.prodMk_nhds (tendsto_const_nhds (x := v)))
  simpa only [Function.comp_def, fun j => reconstruct (hw j)] using H

end Interp
end
end RenewalQEC.Methods
