import RenewalQEC.MethodsPairFloors

/-! # A.6. First correction to the two boundary gaps on p = u², q = u

For K = 2 only single-event histories can contribute to the derivative
of the normalized mass at zero. One neighboring step can leak into
the boundary record through a single readout error.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors


def recur (b : Bool) (u : ℝ) : ℝ := if b then 3/4 else u^2

def term (b : Bool) (x : Hist 2) (t : Time 2) (d : Bool) (u : ℝ) :=
  u^(2*(degree x-1)) * amplitude (u^2) (recur b u) x * emission u x (conflict t) d

def scaled (b : Bool) (t : Time 2) (d : Bool) (u : ℝ) :=
  ∑ x, term b x t d u

theorem scaled_eq (b : Bool) (t : Time 2) (d : Bool) {u : ℝ} (hu : 0 < u) :
    scaled b t d u = table 2 (u^2) (recur b u) u (conflict t) d / u^2 := by
  rw [table,Finset.sum_div,scaled]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases he : degree x = 0
  · rcases x with ⟨a,b',c,F⟩
    have ha : a = none ∧ b' = none ∧ c = none ∧ F = ∅ := by
      cases a <;> cases b' <;> cases c <;> simp [degree] at he ⊢; tauto
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
    simp [term,emission,observe,state,conflict,pair_empty (by decide : 0 < 2)]
  · rw [term, factorized, pow_mul,pow_sub₀ _ (by positivity) (by omega : 1 ≤ degree x),pow_one]
    ring

theorem amp_diff (b : Bool) (x : Hist 2) :
    HasDerivAt (fun u : ℝ => amplitude (u^2) (recur b u) x) 0 0 := by
  let f (p : ℝ) := amplitude p (if b then 3/4 else p) x
  have hd : DifferentiableAt ℝ f 0 := by
    have h (a : Atom 2) : DifferentiableAt ℝ
        (fun p : ℝ => factor p (if b then 3/4 else p) a) 0 := by
      rcases a with _|_|i <;> simp only [factor,quietMass,rate] <;> split_ifs <;> fun_prop
    exact (((h _).mul (h _)).mul (h _)).mul (by fun_prop :
      DifferentiableAt ℝ (fun p : ℝ => (1/2:ℝ)^x.2.2.2.card * (1-p/2)^(2+1-x.2.2.2.card)) 0)
  have hs : HasDerivAt (fun u : ℝ => u^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).pow 2
  have h : HasDerivAt f (deriv f 0) ((0:ℝ)^2) := by simpa using hd.hasDerivAt
  simpa [Function.comp_def,f,recur] using h.comp (h := fun u : ℝ => u^2) 0 hs

theorem em_diff (x : Hist 2) (t : Time 2) (d : Bool) :
    DifferentiableAt ℝ (fun u => emission u x (conflict t) d) 0 := by
  simp only [emission,readout,Fin.prod_univ_two]
  split_ifs <;> fun_prop

theorem term_diff (b : Bool) (x : Hist 2) (t : Time 2) (d : Bool) :
    HasDerivAt (term b x t d)
      (if degree x = 1 then amplitude 0 (recur b 0) x *
        deriv (fun u => emission u x (conflict t) d) 0 else 0) 0 := by
  unfold term
  by_cases he : degree x = 0
  · rcases x with ⟨a,b',c,F⟩
    have ha : a = none ∧ b' = none ∧ c = none ∧ F = ∅ := by
      cases a <;> cases b' <;> cases c <;> simp [degree] at he ⊢; tauto
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
    simp [emission,observe,state,conflict,pair_empty (by decide : 0 < 2),degree]
    exact hasDerivAt_const _ _
  have h := (((hasDerivAt_id' (0:ℝ)).pow (2*(degree x-1))).mul (amp_diff b x)).mul
    (em_diff x t d).hasDerivAt
  by_cases ha : degree x = 1
  · simpa [ha,Pi.mul_def] using h
  · simpa [ha,Pi.mul_def,zero_pow (by omega : 2*(degree x - 1) ≠ 0),
      zero_pow (by omega : 2*(degree x - 1) - 1 ≠ 0)] using h

end PairFloors
end
end RenewalQEC.Methods
