import RenewalQEC.GBorderStarts

/-! # G.5. Exceptional one-edge paths -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def short (m : ℕ) : Finset (Pos m) :=
  univ.image fun z : Bool × Bool =>
    (if z.1 then Fin.last (2*m) else 0,
      if z.2 then (⟨m+min m 1,by omega⟩ : Axis m) else ⟨m-1,by omega⟩)

theorem short_size (m : ℕ) : (short m).card ≤ 4 :=
  card_image_le.trans (by simp)

theorem short_mem (u : Outer m) (i : Fin (2*m)) (h : touches (contact i) u.val)
    (he : u.val.1 = 0 ∨ u.val.1 = Fin.last (2*m)) : u.val ∈ short m := by
  have ho := off_mid u
  have hx := (bucket_iff i u.val.2 (bucket i (center m))).mp h.2
  have hm := (bucket_iff i (center m) (bucket i (center m))).mp rfl
  simp only [Ne,Fin.ext_iff,center] at ho hx hm
  refine mem_image.mpr ⟨(decide (u.val.1 = Fin.last (2*m)),decide (m < u.val.2.val)),
    mem_univ _,Prod.ext ?_ ?_⟩
  · rcases he with ht|ht <;> simp [ht]
  simp only [decide_eq_true_eq,Fin.ext_iff]
  split <;> simp only <;> omega

theorem rim_leaf (u : Pos m) (he : u.1 = 0 ∨ u.1 = Fin.last (2*m)) : u ∈ rim m := by
  refine mem_union_left _ ?_
  rcases he with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨u.2,mem_univ _,Prod.ext h.symm rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨u.2,mem_univ _,Prod.ext h.symm rfl⟩)

theorem rim_contact (u : Outer m) (i : Fin (2*m)) (h : touches (contact i) u.val) :
    u.val ∈ rim m := by
  have hj := ((contact_pair i u.val.2).mp h.2).resolve_left (off_mid u)
  refine mem_union_right _ (mem_image.mpr ?_)
  rcases h.1 with he|he
  · exact ⟨(i,false),mem_univ _,Prod.ext he.symm hj.symm⟩
  exact ⟨(i,true),mem_univ _,Prod.ext he.symm hj.symm⟩

end
end RenewalQEC.Distance.Surface.Square.Column
