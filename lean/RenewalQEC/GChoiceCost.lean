import RenewalQEC.GAssigned

/-! # G.5. Exact summation over opposite terminal-bit assignments -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

variable {X : Type} [Fintype X] [DecidableEq X]

def prescribe (S : Finset X) (x : S → Bool) (u : X) : Option Bool :=
  if h : u ∈ S then some (x ⟨u,h⟩) else none

def choiceMass (t : ℝ) (S : Finset X) (x : S → Bool) :=
  ∏ u, priorProb t (prescribe S x u)

theorem choice_eq (t : ℝ) (S : Finset X) (x : S → Bool) :
    choiceMass t S x = ∏ i, bern t (x i) := by
  unfold choiceMass
  rw [← prod_subset (subset_univ S) (by
    intro i _ hi
    simp [prescribe,hi,priorProb])]
  rw [← prod_attach]
  exact prod_congr rfl fun i _ => by simp [prescribe,i.property,priorProb]

theorem choice_nn (ht : t ∈ Set.Ioo (0:ℝ) 1) (S : Finset X) (x : S → Bool) :
    0 ≤ choiceMass t S x := prod_nonneg fun _ _ => (prior_pos ht _).le

theorem sum_choices (ht : t ∈ Set.Ioo (0:ℝ) 1) (S : Finset X) :
    ∑ x : S → Bool, √(choiceMass t S x * choiceMass t S (fun u => !(x u))) =
      (2*√(t*(1-t)))^S.card := by
  have hn (b : Bool) : 0 ≤ bern t b := by cases b <;> simp [bern] <;> linarith [ht.1,ht.2]
  simp only [choice_eq,← prod_mul_distrib,sqrt_prod _ (fun i _ => mul_nonneg (hn _) (hn _))]
  rw [← Fintype.prod_sum (fun _ : S => fun b : Bool => √(bern t b*bern t (!b)))]
  simp only [edge_charge ⟨ht.1.le,ht.2.le⟩,prod_const,card_univ,Fintype.card_coe]

end
end RenewalQEC.Distance.Surface.Square.Column
