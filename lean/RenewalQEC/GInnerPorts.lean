import RenewalQEC.GShort

/-! # G.5. Edges with zero, one or two constrained endpoints -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def inner (g : Gate m) := g ≠ contact g.1
def ports (u : Pos m) := (adjacent u).filter inner
def leaf (u : Pos m) := u.1 = 0 ∨ u.1 = Fin.last (2*m)
def loose (u : Pos m) := (ports u).card ≤ 1

theorem mem_ports (u : Pos m) (g : Gate m) :
    g ∈ ports u ↔ touches g u ∧ inner g := by
  simp [ports,adjacent]

theorem ports_card (u : Pos m) : (ports u).card ≤ 2 :=
  (card_filter_le _ _).trans (two_checks _)

theorem contact_loose (u : Pos m) (i : Fin (2*m)) (h : touches (contact i) u) :
    loose u := by
  refine (card_le_card ?_).trans (next_check h)
  intro g hg
  obtain ⟨hm,hi⟩ := mem_filter.mp hg
  exact mem_erase.mpr ⟨fun e => hi (by rw [e];rfl),hm⟩

theorem leaf_loose (u : Pos m) (h : leaf u) : loose u := by
  refine card_le_one.mpr ?_
  intro g hg k hk
  obtain ⟨⟨hg1,hg2⟩,_⟩ := (mem_ports _ _).mp hg
  obtain ⟨⟨hk1,hk2⟩,_⟩ := (mem_ports _ _).mp hk
  simp only [leaf,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,Fin.val_zero,Fin.val_last] at h hg1 hk1
  have hi : g.1 = k.1 := Fin.ext (by omega)
  exact Prod.ext hi (hg2.symm.trans (by rw [hi,hk2]))

theorem incident_level (u : Pos m) (i : Fin (2*m))
    (h : u.1 = i.castSucc ∨ u.1 = i.succ) :
    touches (contact i) u ∨ (i,bucket i u.2) ∈ ports u := by
  by_cases he : bucket i u.2 = bucket i (center m)
  · exact .inl ⟨h,he⟩
  exact .inr ((mem_ports _ _).mpr ⟨⟨h,rfl⟩,fun e =>
    he (congrArg (fun g : Gate m => g.2) e)⟩)

theorem on_rim (u : Outer m) (h : loose u.val) : u.val ∈ rim m := by
  by_cases hl : leaf u.val
  · exact rim_leaf u.val hl
  simp only [leaf,Fin.ext_iff,Fin.val_zero,Fin.val_last] at hl
  let i : Fin (2*m) := ⟨u.val.1.val-1,by omega⟩
  let j : Fin (2*m) := ⟨u.val.1.val,by omega⟩
  rcases incident_level u.val i (.inr (Fin.ext (by simp [i]; omega))) with hi|hi
  · exact rim_contact u _ hi
  rcases incident_level u.val j (.inl rfl) with hj|hj
  · exact rim_contact u _ hj
  have he := card_le_one.mp h _ hi _ hj
  have h0 : i = j := congrArg Prod.fst he
  simp only [Fin.ext_iff,i,j] at h0
  omega

theorem no_ports (u : Outer m) (h : ports u.val = ∅) : u.val ∈ short m := by
  have he (i : Fin (2*m)) (hi : u.val.1 = i.castSucc ∨ u.val.1 = i.succ) :
      touches (contact i) u.val := (incident_level u.val i hi).resolve_right (by simp [h])
  have hm : 0 < m := by
    have ho := off_mid u
    simp only [Ne,Fin.ext_iff,center] at ho
    omega
  by_cases ht : u.val.1 = 0
  · exact short_mem u ⟨0,by omega⟩ (he _ (.inl ht)) (.inl ht)
  have ht' : u.val.1.val ≠ 0 := fun hh => ht (Fin.ext hh)
  let i : Fin (2*m) := ⟨u.val.1.val-1,by omega⟩
  have hi := he i (.inr (Fin.ext (by simp [i]; omega)))
  refine short_mem u i hi (.inr ?_)
  by_contra hb
  simp only [Fin.ext_iff,Fin.val_last] at hb
  let j : Fin (2*m) := ⟨u.val.1.val,by omega⟩
  have hij := contact_unique u i j hi (he j (.inl rfl))
  simp only [Fin.ext_iff,i,j] at hij
  omega

end
end RenewalQEC.Distance.Surface.Square.Column
