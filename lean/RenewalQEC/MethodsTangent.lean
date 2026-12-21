import RenewalQEC.SyndromeIdentification
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # B.2. The tangent cone in the five calibration coordinates

In order the coordinates are event rate, the two return probabilities,
and two readout rates. Both illustrative laws are interior to every
other constraint. Use nonnegative scalars in the contingent cone.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


abbrev Param := Fin 5 → ℝ

def center (b : Bool) : Param :=
  fun i => if i = 0 then 1/3 else if i = 1 then 0 else if i.val = 2 then
    (if b then 8/9 else 2/3) else if i.val = 3 then 1/20 else 1/10

def feasible : Set Param := {x |
  0 < x 0 ∧ x 0 < 1/2 ∧ (∀ i ∈ ({3,4} : Finset (Fin 5)), 0 < x i ∧ x i < 1/2) ∧
  ∃ L : WaitingTimeLaw, L.rate = x 0 ∧ returnProb L.pmf 1 = x 1 ∧ returnProb L.pmf 2 = x 2}

def half : Set Param := {x | 0 ≤ x 1}

theorem neighborhood (b : Bool) : ∀ᶠ x in 𝓝 (center b), x ∈ feasible ↔ x ∈ half := by
  have ht (i : Fin 5) : Tendsto (fun x : Param => x i) (𝓝 (center b)) (𝓝 (center b i)) :=
    (continuous_apply i).tendsto _
  have hf := (ht 2).sub ((ht 1).pow 2)
  have hr := (ht 1).add hf
  have hg := (((ht 1).const_mul 2).const_sub 3).sub hf
  have hu := (tendsto_const_nhds (x := (1:ℝ))).div (ht 0) (by norm_num [center,Fin.ext_iff])
  filter_upwards [(ht 0).eventually_const_lt (by norm_num [center,Fin.ext_iff] : 0 < center b 0),
    (ht 0).eventually_lt_const (by norm_num [center,Fin.ext_iff] : center b 0 < 1/2),
    (ht 3).eventually_const_lt (by norm_num [center,Fin.ext_iff] : 0 < center b 3),
    (ht 3).eventually_lt_const (by norm_num [center,Fin.ext_iff] : center b 3 < 1/2),
    (ht 4).eventually_const_lt (by norm_num [center,Fin.ext_iff] : 0 < center b 4),
    (ht 4).eventually_lt_const (by norm_num [center,Fin.ext_iff] : center b 4 < 1/2),
    hf.eventually_const_lt (show 0 < center b 2 - center b 1 ^ 2 by cases b <;> norm_num [center,Fin.ext_iff]),
    hr.eventually_lt_const (show center b 1 + (center b 2 - center b 1 ^ 2) < 1 by cases b <;> norm_num [center,Fin.ext_iff]),
    hg.eventually_lt hu (by cases b <;> norm_num [center,Fin.ext_iff])] with x hp hp' hl hl' hd hd' h₂ hτ hm
  have hread : ∀ i ∈ ({3,4} : Finset (Fin 5)), 0 < x i ∧ x i < 1/2 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨hl,hl'⟩
    · exact ⟨hd,hd'⟩
  let r (k : ℕ) := if k = 1 then x 1 else x 2
  have he := (admissible_three_round_cone_iff hp hp' r).1
  simp only [r,show (2:ℕ) ≠ 1 by decide,↓reduceIte] at he
  change 3 - 2*x 1 - (x 2 - x 1^2) < 1/x 0 at hm
  simp only [feasible,half,Set.mem_setOf_eq,hp,hp',he,h₂.le,hτ,hm.le,and_true,true_and]
  exact and_iff_right hread

theorem tangent (b : Bool) : tangentConeAt ℝ≥0 feasible (center b) = half := by
  ext y
  constructor
  · intro h
    obtain ⟨α,l,hl,c,d,hd,hs,hy⟩ := exists_fun_of_mem_tangentConeAt h
    have hx : Tendsto (fun i => center b + d i) l (𝓝 (center b)) := by
      simpa using hd.const_add (center b)
    have hm := (continuous_apply (1 : Fin 5) (A := fun _ => ℝ)).continuousAt.tendsto.comp hy
    refine ge_of_tendsto hm ?_
    filter_upwards [hs,hx.eventually (neighborhood b)] with i hi he
    have hn := he.mp hi
    change 0 ≤ (center b + d i) 1 at hn
    simp only [Pi.add_apply,show center b 1 = 0 by rfl,zero_add] at hn
    change 0 ≤ (c i : ℝ) * d i 1
    exact mul_nonneg (c i).property hn
  · intro h
    have ht : Tendsto (fun a : ℝ≥0 => center b + a • y) (𝓝[>] 0) (𝓝 (center b)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Continuous (fun a : ℝ≥0 => center b + a • y) by fun_prop).tendsto 0
    refine mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr (nhdsGT_le_nhdsNE (0:ℝ≥0))) ?_
    filter_upwards [ht.eventually (neighborhood b)] with a ha
    apply ha.mpr
    change 0 ≤ (center b + a • y) 1
    rw [Pi.add_apply,show center b 1 = 0 by rfl,zero_add]
    exact mul_nonneg a.property h

end Fit
end
end RenewalQEC.Methods
