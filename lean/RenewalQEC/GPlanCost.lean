import RenewalQEC.GPlanWire

/-! # G.5. Only the central strip of cap rows and boundary checks incurs a cost -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I : Type} {m M : ℕ}

def Plan.capRows (D : Plan I m M) := univ.filter (fun i => D.row i = none)
def Plan.joins (D : Plan I m M) := univ.filter (fun i => D.border i)
def Plan.budget (D : Plan I m M) :=
  D.capRows.card * (2*m+1) + D.joins.card * (m+1) * 2

theorem Plan.cost (D : Plan I m M) (f : Axis m → Bool) (a : Vector3 m) :
    (D.wire f a).cost ≤ D.budget := by
  refine Nat.add_le_add ?_ ?_
  · let s := D.capRows ×ˢ (univ : Finset (Axis m))
    let g (u : Axis M × Axis m) := (u.1,place D.fits u.2)
    have he : s.card = D.capRows.card * (2*m+1) := by simp [s,Axis]
    rw [← he]
    refine (card_le_card ?_).trans (card_image_le (s := s) (f := g))
    intro u hu
    change u ∈ univ.filter (fun u => (D.hold f u).isSome) at hu
    have hx := (mem_filter.mp hu).2
    unfold Plan.hold at hx
    split at hx
    · rename_i j hi hj
      exact mem_image.mpr ⟨(u.1,j),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,
        mem_univ _⟩,Prod.ext rfl (locate_spec hj).symm⟩
    contradiction
  · let s := (D.joins ×ˢ (univ : Finset (Fin (m+1)))) ×ˢ (univ : Finset (Fin 2))
    let g (u : (Fin (2*M) × Fin (m+1)) × Fin 2) :=
      ((u.1.1,placeGroup D.fits u.1.1.val u.1.2),u.2)
    have he : s.card = D.joins.card * (m+1) * 2 := by simp [s]
    rw [← he]
    refine (card_le_card ?_).trans (card_image_le (s := s) (f := g))
    intro u hu
    change u ∈ univ.filter (fun u => (D.lock a u).isSome) at hu
    have hx := (mem_filter.mp hu).2
    unfold Plan.lock at hx
    split at hx
    · rename_i j hi hj
      exact mem_image.mpr ⟨((u.1.1,j),u.2),mem_product.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,mem_univ _⟩,mem_univ _⟩,
        Prod.ext (Prod.ext rfl (locate_spec hj).symm) rfl⟩
    contradiction

end
end RenewalQEC.Distance.Surface.Square
