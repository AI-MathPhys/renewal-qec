import RenewalQEC.GMinimum

/-! # G.1. The off-diagonal Chernoff base, independent of distance -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p v w : ℝ}

def A (K : ℕ) (p v : ℝ) (z : Boundary) :=
  edgePair (quietMass K p v) (p*(1-v)) (p*v) z /
    max (2*√(p*quietMass K p v)) (2*√(p*(1-v))*(√(quietMass K p v)+√(p*v)))

def Z (K : ℕ) (p v w : ℝ) (t : ℝ) :=
  moment (A K p v) (A K p w ∘ toggle true) t

def pairBase (K : ℕ) (p v w : ℝ) := sInf (Z K p v w '' Set.Icc 0 1)

theorem shift_eq (K : ℕ) (p v w : ℝ) (s : Bool) (t : ℝ) :
    moment (A K p v) (A K p w ∘ toggle s) t = Z K p v w t := by
  cases s
  · simp [moment,Z,A,toggle,edgePair,Fintype.sum_prod_type]
    ring
  · rfl

theorem pair_min (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, Z K p v w t = pairBase K p v w ∧
      ∀ u ∈ Set.Icc (0:ℝ) 1, Z K p v w t ≤ Z K p v w u := by
  obtain ⟨m,hd⟩ := (distance_grows K).exists
  obtain ⟨t,ht,hm⟩ := (G.physical hd hv).interior (G.physical hd hw) true
  refine ⟨t,ht,?_,hm⟩
  exact (IsLeast.csInf_eq (s := Z K p v w '' Set.Icc 0 1) (a := Z K p v w t)
    ⟨⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact hm u hu⟩).symm

theorem posA (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1) (z : Boundary) : 0 < A K p v z := by
  obtain ⟨m,hd⟩ := (distance_grows K).exists
  exact (G.law hd hv).scaled_pos _

theorem pair_pos (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    0 < pairBase K p v w := by
  obtain ⟨t,_,he,_⟩ := pair_min G hv hw
  rw [← he]
  exact sum_pos (fun i _ => mul_pos (rpow_pos_of_pos (posA G hv i) _)
    (rpow_pos_of_pos (posA G hw (toggle true i)) _)) univ_nonempty

theorem pair_sharp (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (s : Bool) :
    ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ n : ℕ,
      c*pairBase K p v w^n ≤ √((n:ℝ)+1)*overlap (A K p v) (A K p w ∘ toggle s) n ∧
      √((n:ℝ)+1)*overlap (A K p v) (A K p w ∘ toggle s) n ≤ k*pairBase K p v w^n := by
  obtain ⟨t,ht,he,hm⟩ := pair_min G hv hw
  rw [← he,← shift_eq K p v w s]
  refine sharp_at_minimum (posA G hv) (fun i => posA G hw (toggle s i)) ?_ ht
    (fun u hu => (shift_eq K p v w s t).le.trans ((hm u hu).trans (shift_eq K p v w s u).ge))
  by_contra! hh
  obtain ⟨m,hd⟩ := (distance_grows K).exists
  have aux (P : Law K m p) : P.scaled (toggle s (false,false)) < P.scaled (false,false) := by
    refine (div_lt_div_iff_of_pos_right P.base_pos).mpr ?_
    have h : P.b < P.a := by linarith [P.hp,P.hb',P.ha]
    cases s <;> exact h
  have hl : A K p v (toggle s (false,false)) < A K p v (false,false) := aux (G.law hd hv)
  rw [hh,hh,Law.twice] at hl
  exact (lt_irrefl _) (hl.trans (aux (G.law hd hw)))

end
end RenewalQEC.Distance.SuppG
