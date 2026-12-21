import RenewalQEC.MethodsPatchColumns

/-! # F.2 and A.6. Exact X distance, including the two orientations of pair faults -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Patch

variable {m K : ℕ}

def sites (x : Point m → Bool) := Finset.univ.filter (fun i => x i = true)
def spans (x : Point m → Bool) := (∀ s, parity x s = 1) ∧ logical x = -1
def width (x : Point m → Bool) := ((sites x).image Prod.snd).card

theorem all_columns {x : Point m → Bool} (hx : spans x) :
    (sites x).image Prod.snd = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  by_contra h
  have hfalse (i : Side m) : x (i,j) = false := by
    by_contra! ht
    exact h (Finset.mem_image.mpr ⟨(i,j),by simp [sites,ht],rfl⟩)
  have h1 := (columns hx.1 j).trans hx.2
  norm_num [column,hfalse,paritySign] at h1

theorem lower {x : Point m → Bool} (hx : spans x) :
    width x = 2*m+1 ∧ 2*m+1 ≤ (sites x).card := by
  have h : width x = 2*m+1 := by rw [width,all_columns hx,Finset.card_univ,Fintype.card_fin]
  exact ⟨h,h ▸ (show width x ≤ (sites x).card from Finset.card_image_le)⟩

def line (m : ℕ) := toggle (m := m) (fun _ => false) true

theorem row_logical (m : ℕ) : spans (line m) ∧ (sites (line m)).card = 2*m+1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s
    cases s with
    | inl j =>
      change selected (line m) j = 1
      rw [line,selected_toggle]
      simp [selected,paritySign]
    | inr j =>
      change other (line m) j = 1
      rw [line,other_toggle]
      cases j <;> simp [other,paritySign]
  · rw [line,logical_toggle]
    simp [logical,paritySign]
  · have h : sites (line m) = Finset.univ.image (row m) := by
      ext ⟨i,j⟩
      simp [sites,line,toggle,row,eq_comm]
    rw [h,Finset.card_image_of_injective _ (row_inj m),Finset.card_univ,Fintype.card_fin]

theorem distance (m : ℕ) :
    IsLeast {k : ℕ | ∃ x : Point m → Bool, spans x ∧ (sites x).card = k} (2*m+1) := by
  refine ⟨⟨line m,row_logical m⟩,?_⟩
  rintro k ⟨x,hx,rfl⟩
  exact (lower hx).2

def combine (x y : Point m → Bool) := fun i => x i ^^ y i

theorem subadditive (x y : Point m → Bool) :
    width (combine x y) ≤ width x + width y := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le
    ((sites x).image Prod.snd) ((sites y).image Prod.snd))
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  have hor : x i = true ∨ y i = true := by
    simp [sites,combine] at hi
    cases h : x i <;> cases g : y i <;> simp_all
  rcases hor with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,by simp [sites,h],rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,by simp [sites,h],rfl⟩)

/-- Any two single-column events, including arbitrary vertical pairs, fail
to make a logical. Three singles suffice by the row construction. -/
theorem vertical {x y : Point 1 → Bool} (hx : width x ≤ 1) (hy : width y ≤ 1) :
    ¬ spans (combine x y) := by
  intro h
  have := (lower h).1
  have := subadditive x y
  omega

theorem horizontal :
    (∀ x : Point 1 → Bool, (sites x).card ≤ 2 → ¬ spans x) ∧
    ∃ x y : Point 1 → Bool, (sites x).card = 2 ∧ (sites y).card = 1 ∧
      (∀ i ∈ sites x, i.1 = 0) ∧ spans (combine x y) := by
  constructor
  · intro x hx h
    have := (lower h).2
    omega
  let x : Point 1 → Bool := fun i => decide (i.1 = 0 ∧ i.2 ≠ 2)
  let y : Point 1 → Bool := fun i => decide (i.1 = 0 ∧ i.2 = 2)
  have h : combine x y = line 1 := by
    funext i
    by_cases hr : i.1 = 0 <;> by_cases hc : i.2 = 2 <;> simp [combine,x,y,line,toggle,hr,hc]
  refine ⟨x,y,by decide,by decide,?_,h ▸ (row_logical 1).1⟩
  intro i hi
  simp [sites,x] at hi
  exact hi.1

end Patch

end
end RenewalQEC.Methods
