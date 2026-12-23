import RenewalQEC.GSyndrome

/-! # C.4. A decoder for the side records alone -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


def quietSet (x : Pattern 2 m) := univ.filter (fun i => x i = zero)
def good (x : Pattern 2 m) := m < (quietSet x).card

theorem unique_lift {x y : Pattern 2 m} (he : clean x = clean y)
    (hx : good x) (hy : good y) : x = y := by
  obtain ⟨z,rfl⟩ := compatible he
  have h : z = zero := by
    by_contra hz
    have hd : Disjoint (quietSet x) (quietSet (shift z ∘ x)) := by
      apply disjoint_left.mpr
      intro i hi hj
      have hu := (mem_filter.mp hi).2
      have hv := (mem_filter.mp hj).2
      rw [Function.comp_apply,hu] at hv
      exact displaced z hz hv
    have hc := card_le_univ (quietSet x ∪ quietSet (shift z ∘ x))
    rw [card_union_of_disjoint hd,Fintype.card_fin] at hc
    unfold good at *
    omega
  subst z
  funext i
  refine Prod.ext ?_ ?_
  · funext j
    change (x i).1 j = (false ^^ (x i).1 j)
    simp
  change (x i).2 = (false ^^ (x i).2)
  simp

/-- On success this chooses the unique strict-majority lift. Any choice
on the remaining records is admissible in the failure estimate. -/
def restore (s : Row 2 m) : Pattern 2 m :=
  if h : ∃ x : Pattern 2 m, clean x = s ∧ good x then Classical.choose h else fun _ => zero

theorem restore_good {x : Pattern 2 m} (hx : good x) : restore (clean x) = x := by
  have h : ∃ y : Pattern 2 m, clean y = clean x ∧ good y := ⟨x,rfl,hx⟩
  rw [restore,dif_pos h]
  exact unique_lift (Classical.choose_spec h).1 (Classical.choose_spec h).2 hx

def bias (u : ℝ) (i : Site 2) := if i = zero then u⁻¹ else u

theorem majorize {u : ℝ} (hu : 1 ≤ u) (x : Pattern 2 m) (hx : ¬good x) :
    1 ≤ ∏ i, bias u (x i) := by
  have h : 0 < u := by linarith
  have hn : (quietSet x).card ≤ m := le_of_not_gt hx
  rw [← prod_mul_prod_compl (quietSet x)]
  have he : ∏ i ∈ quietSet x, bias u (x i) = (u^(quietSet x).card)⁻¹ := by
    rw [prod_congr (rfl : quietSet x = _) (fun i hi => show bias u (x i) = u⁻¹ from
      if_pos (mem_filter.mp hi).2),prod_const,inv_pow]
  have hf : ∏ i ∈ (quietSet x)ᶜ, bias u (x i) = u^((quietSet x)ᶜ.card) := by
    rw [prod_congr (rfl : (quietSet x)ᶜ = _) (fun i hi => show bias u (x i) = u from
      if_neg (fun hh => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,hh⟩))),prod_const]
  rw [he,hf,inv_mul_eq_div,one_le_div (by positivity),card_compl,Fintype.card_fin]
  exact pow_le_pow_right₀ hu (by omega)

end
end RenewalQEC.Distance.TwoRecords.Words
