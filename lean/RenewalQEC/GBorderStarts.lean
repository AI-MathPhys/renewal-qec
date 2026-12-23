import RenewalQEC.GRowSpan

/-! # G.5. Candidate bulk path supports by length -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def rim (m : ℕ) : Finset (Pos m) :=
  (univ.image fun j => ((0 : Axis m),j)) ∪
    (univ.image fun j => ((Fin.last (2*m)),j)) ∪
    (univ.image fun i : Fin (2*m) × Bool => (spoke i).val)

theorem rim_size (m : ℕ) : (rim m).card ≤ 4*side m := by
  have ht := card_image_le (s := univ) (f := fun j : Axis m => ((0 : Axis m),j))
  have hb := card_image_le (s := univ) (f := fun j : Axis m => ((Fin.last (2*m)),j))
  have hc := card_image_le (s := univ) (f := fun i : Fin (2*m) × Bool => (spoke i).val)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Axis] at ht hb hc
  unfold rim side
  refine (card_union_le _ _).trans ?_
  exact (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ht hb)) hc).trans (by omega)

def candidates (m n : ℕ) : Finset (Finset (Pos m)) :=
  (rim m).biUnion fun u => (trails u none n).image (spanSet u)

theorem candidates_bound (m n : ℕ) : (candidates m n).card ≤ 8*side m*3^n := by
  refine card_biUnion_le.trans ?_
  trans ∑ _u ∈ rim m, 2*3^n
  · exact sum_le_sum fun u _ => card_image_le.trans (trail_count u n)
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (rim_size m)).trans_eq (by ring)

theorem candidate_interval {n : ℕ} {s : Finset (Pos m)} (h : s ∈ candidates m n) :
    ∃ a b : ℕ, b-a ≤ n+1 ∧ ∀ y ∈ s, a ≤ y.1.val ∧ y.1.val < b := by
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact trail_span hx

end
end RenewalQEC.Distance.Surface.Square.Column
