import RenewalQEC.GPairContinuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # G.1. Strict convexity and uniqueness of the optimizing tilt -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval
variable {K : ℕ} {p v w : ℝ}

theorem strict_moment {X : Type} [Fintype X] {P Q : X → ℝ}
    (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i) (hne : ∃ i, P i ≠ Q i) :
    StrictConvexOn ℝ Set.univ (moment P Q) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb hab
  let f (i : X) (u : ℝ) := u*(log (P i)-log (Q i))+log (Q i)
  have he (i : X) (u : ℝ) : P i ^ u * Q i ^ (1-u) = exp (f i u) := by
    rw [rpow_def_of_pos (hp i),rpow_def_of_pos (hq i),← exp_add]
    unfold f
    ring_nf
  have hf (i : X) : f i (a*x+b*y) = a*f i x+b*f i y := by
    unfold f
    linear_combination -log (Q i)*hab
  simp only [smul_eq_mul,moment,he,hf,mul_sum,← sum_add_distrib]
  refine sum_lt_sum (fun i _ => strictConvexOn_exp.convexOn.2 (Set.mem_univ (f i x))
    (Set.mem_univ (f i y)) ha.le hb.le hab) ?_
  obtain ⟨i,hi⟩ := hne
  have hd : log (P i) ≠ log (Q i) := by
    intro hh
    apply hi
    rw [← exp_log (hp i),hh,exp_log (hq i)]
  have hs : f i x ≠ f i y := fun h =>
    hxy (mul_right_cancel₀ (sub_ne_zero.mpr hd) (add_right_cancel h))
  exact ⟨i,mem_univ _,strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hs ha hb hab⟩

theorem opposite_atoms (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1) (s : Bool) :
    A K p v (toggle s (false,false)) < A K p v (false,false) := by
  obtain ⟨m,hd⟩ := (distance_grows K).exists
  let P := G.law hd hv
  change P.scaled _ < P.scaled _
  refine (div_lt_div_iff_of_pos_right P.base_pos).mpr ?_
  have h : P.b < P.a := by linarith [P.hp,P.hb',P.ha]
  cases s <;> exact h

theorem strict_Z (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    StrictConvexOn ℝ Set.univ (Z K p v w) := by
  refine strict_moment (posA G hv) (fun i => posA G hw (toggle true i)) ?_
  by_contra! hh
  have hl := opposite_atoms G hv true
  simp only [hh,Function.comp_apply,Law.twice] at hl
  exact (lt_irrefl _) (hl.trans (opposite_atoms G hw true))

theorem pair_unique (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    ∃! t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ Z K p v w t = pairBase K p v w := by
  obtain ⟨t,ht,he,hm⟩ := pair_min G hv hw
  refine ⟨t,⟨⟨ht.1.le,ht.2.le⟩,he⟩,?_⟩
  rintro u ⟨hu,hu'⟩
  by_contra h
  have hs := (strict_Z G hv hw).2 (Set.mem_univ u) (Set.mem_univ t) h
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at hs
  have hl := hm (1/2*u+1/2*t)
    ⟨by linarith [hu.1,ht.1],by linarith [hu.2,ht.2]⟩
  linarith

end
end RenewalQEC.Distance.SuppG
