import RenewalQEC.GEndpointSet

/-! # G.5. An interval menu indexed by trails and parallel flips -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev Bundle (m : ℕ) := {C : Family m // good C} × Finset (Axis m)
abbrev Parts (D : Bundle m) := (↥D.1.val) ⊕ (↥D.2)
def order (D : Bundle m) : Fin (D.1.val.card+D.2.card) ≃ Parts D :=
  (Fintype.equivFinOfCardEq (by simp [Parts])).symm

def L (D : Bundle m) : Parts D → ℕ
  | .inl c => (valid_span (D.1.property.1 c.val c.property)).choose
  | .inr i => i.val.val

def R (D : Bundle m) : Parts D → ℕ
  | .inl c => (valid_span (D.1.property.1 c.val c.property)).choose_spec.choose
  | .inr i => i.val.val+1

def length (D : Bundle m) : Parts D → ℕ
  | .inl c => c.val.card
  | .inr _ => 1

theorem length_sum (D : Bundle m) :
    ∑ i, length D (order D i) = (sites D.1.val).card + D.2.card := by
  rw [Equiv.sum_comp (order D) (length D),Fintype.sum_sum_type,sites_size D.1.property]
  simp only [length,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one]
  congr 1
  exact sum_attach _ _

theorem span_length (D : Bundle m) (j : Parts D) : R D j-L D j ≤ length D j := by
  cases j with
  | inl c => exact (valid_span (D.1.property.1 c.val c.property)).choose_spec.choose_spec.1
  | inr i => simp [R,L,length]

def leftAt (D : Bundle m) := L D ∘ order D
def rightAt (D : Bundle m) := R D ∘ order D

theorem in_interval (D : Bundle m) (i : Axis m)
    (h : i ∈ D.2 ∨ ∃ u ∈ sites D.1.val, u.1 = i) :
    ∃ j, leftAt D j ≤ i.val ∧ i.val < rightAt D j := by
  have he : ∃ j, L D j ≤ i.val ∧ i.val < R D j := by
    rcases h with hi|⟨u,hu,rfl⟩
    · exact ⟨.inr ⟨i,hi⟩,le_rfl,Nat.lt_succ_self _⟩
    obtain ⟨c,hc,hv⟩ := sites_mem.mp hu
    exact ⟨.inl ⟨c,hc⟩,(valid_span (D.1.property.1 c hc)).choose_spec.choose_spec.2 u hv⟩
  obtain ⟨j,hj⟩ := he
  exact ⟨(order D).symm j,by simpa only [leftAt,rightAt,Function.comp_apply,Equiv.apply_symm_apply] using hj⟩

theorem covered_iff {X : Type} [Fintype X] (a b : X → ℕ) (i : ℕ) :
    Line.covered a b i = true ↔ ∃ j, a j ≤ i ∧ i < b j := by
  simp [Line.covered]

theorem in_contact (D : Bundle m) (i : Fin (2*m)) (hi : i ∈ incidentSet D.1.val) :
    (Line.covered (leftAt D) (rightAt D) i.val ||
      Line.covered (leftAt D) (rightAt D) (i.val+1)) = true := by
  obtain ⟨t,ht⟩ := (mem_filter.mp hi).2
  have he := in_interval D (spoke (i,t)).val.1 (.inr ⟨_,ht,rfl⟩)
  have hh : Line.covered (leftAt D) (rightAt D) (spoke (i,t)).val.1.val = true :=
    (covered_iff _ _ _).mpr he
  cases t
  · exact Bool.or_eq_true_iff.mpr (.inl hh)
  exact Bool.or_eq_true_iff.mpr (.inr hh)

end
end RenewalQEC.Distance.Surface.Square.Column
