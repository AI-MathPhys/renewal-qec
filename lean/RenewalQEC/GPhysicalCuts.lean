import RenewalQEC.GTiltSquare

/-! # G.5. Coverage of the actual cut events under the tilted measure -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {p v w q r t : ℝ} {m C : ℕ}

abbrev Choice (m : ℕ) := (Axis m × Axis m) × Vector3 m × Vector3 m

def realizes (C : ℕ) (i : Choice m) (s : Pair m) :=
  goodCut s (depth m) (cap C m) i.1.1 i.1.2 ∧
    delta s (low i.1.1) i.1.1 = i.2.1 ∧ delta s i.1.2.val i.1.2 = i.2.2

def successful (C : ℕ) (s : Pair m) :=
  ∃ i ∈ choices m (cap C m), realizes C i s

theorem physical_cuts (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∀ [DecidablePred (@successful m C)],
      (∑ z : Out m × Pair m, if successful C (coupled z.2) then 0
        else tiltMass m p v w q r t z) ≤ exp (-(side m:ℝ)) := by
  obtain ⟨C,hC⟩ := physical_tail h hw hh hr
  refine ⟨C,fun m t ht _ => ?_⟩
  refine le_trans (sum_le_sum fun z _ => ?_) (hC m t ht)
  by_cases he : C*side m < disagreements (coupled z.2)
  · rw [if_pos he]
    split
    · exact tilt_nn h hw ht z
    · exact le_rfl
  rw [if_neg he]
  by_cases hs : kernel p v w q r z.1 z.2 = 0
  · simp [tiltMass,joint,hs]
  obtain ⟨a,b,hg,hi⟩ := square_cuts hs (not_lt.mp he)
  have hok : successful C (coupled z.2) := ⟨_,hi,hg,rfl,rfl⟩
  rw [if_pos hok]

open scoped Classical in
theorem physical_union (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (1-exp (-(side m:ℝ))) ≤
        ∑ i ∈ choices m (cap C m), ∑ z : Out m × Pair m,
          if realizes C i (coupled z.2) then tiltMass m p v w q r t z else 0 := by
  classical
  obtain ⟨C,hC⟩ := physical_cuts h hw hh hr
  refine ⟨C,fun m t ht => ?_⟩
  have he (z : Out m × Pair m) : tiltMass m p v w q r t z ≤
      (if successful C (coupled z.2) then 0 else tiltMass m p v w q r t z) +
      ∑ i ∈ choices m (cap C m), if realizes C i (coupled z.2)
        then tiltMass m p v w q r t z else 0 := by
    have hn (i : Choice m) (_ : i ∈ choices m (cap C m)) :
        0 ≤ if realizes C i (coupled z.2) then tiltMass m p v w q r t z else 0 :=
      ite_nonneg (tilt_nn h hw ht _) le_rfl
    split
    · rename_i H
      obtain ⟨i,hi,hx⟩ := H
      rw [zero_add]
      exact le_trans (by rw [if_pos hx]) (single_le_sum hn hi)
    exact le_add_of_nonneg_right (sum_nonneg hn)
  have hu := sum_le_sum (s := univ) fun z _ => he z
  rw [tilt_one h hw ht,sum_add_distrib] at hu
  rw [sum_comm,sub_le_iff_le_add']
  exact hu.trans (add_le_add (hC m t ht) le_rfl)

end
end RenewalQEC.Distance.Surface.Square
