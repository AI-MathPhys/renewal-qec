import RenewalQEC.GBoxTail

/-! # D.4. A connected outer rim and middle column, with the specified thickening -/
namespace RenewalQEC.Distance.Surface.Square.Boxes
noncomputable section
open Finset Real
open scoped Classical
variable {m L k n s : ℕ} {F S : Finset (Pos m)} {u v : Pos m} {z : Pair m}

def bottom (m : ℕ) : Axis m := Fin.last (2*m)

def skeleton (m : ℕ) := frame m ∪ (univ.image (fun i => (i,(0 : Axis m))) ∪
  univ.image (fun i => (i,bottom m)) ∪ univ.image (fun i => (bottom m,i)))

theorem rim_mem : u ∈ skeleton m ↔
    (u.1 = 0 ∨ u.2 = center m) ∨ (u.2 = 0 ∨ u.2 = bottom m) ∨ u.1 = bottom m := by
  obtain ⟨i,j⟩ := u
  simp [skeleton,frame_mem,eq_comm,or_assoc]

theorem connected_rim (m : ℕ) : Joined (root m) (skeleton m) := by
  have hsub : frame m ⊆ skeleton m := subset_union_left
  refine ⟨hsub (root_mem _),?_⟩
  intro A _ hr hc
  have hf : frame m ⊆ A := frame_closed le_rfl hr (fun a ha b hb => hc a ha b (hsub hb))
  have hv (j : Axis m) (hj : j = 0 ∨ j = bottom m) (i : Axis m) : (i,j) ∈ A := by
    induction i using Fin.induction with
    | zero => exact hf (frame_mem.mpr (.inl rfl))
    | succ i hi =>
      exact hc _ hi _ (rim_mem.mpr (.inr (.inl hj))) (by
        simp only [close,Fin.val_castSucc,Fin.val_succ]; omega)
  have hb (j : Axis m) : (bottom m,j) ∈ A := by
    induction j using Fin.induction with
    | zero => exact hv 0 (.inl rfl) _
    | succ j hj =>
      exact hc _ hj _ (rim_mem.mpr (.inr (.inr rfl))) (by
        simp only [close,Fin.val_castSucc,Fin.val_succ]; omega)
  rintro ⟨i,j⟩ h
  rcases rim_mem.mp h with h|h|h
  · exact hf (frame_mem.mpr h)
  · exact hv _ h _
  · change i = bottom m at h
    subst i
    exact hb _

theorem approach (a b : Axis m) (h : a.val ≤ b.val+n+1) (g : b.val ≤ a.val+n+1) :
    ∃ c : Axis m, a.val ≤ c.val+n ∧ c.val ≤ a.val+n ∧
      b.val ≤ c.val+1 ∧ c.val ≤ b.val+1 := by
  by_cases he : a.val = b.val
  · exact ⟨a,by omega⟩
  by_cases hl : a.val < b.val
  · exact ⟨⟨b.val-1,by omega⟩,by simp only; omega⟩
  exact ⟨⟨b.val+1,by omega⟩,by simp only; omega⟩

theorem Joined.widen (hj : Joined u F) (R : ℕ) : Joined u (zone R F) := by
  have hs : F ⊆ zone R F := fun _ hx => zone_mem.mpr ⟨_,hx,close_self _ _⟩
  refine ⟨hs hj.1,?_⟩
  intro A _ ha hc
  have hi : F ⊆ A ∩ F := hj.2 _ inter_subset_right (mem_inter.mpr ⟨ha,hj.1⟩)
    (fun _ hx _ hy h => mem_inter.mpr ⟨hc _ (mem_inter.mp hx).1 _ (hs hy) h,hy⟩)
  have go (n : ℕ) (hn : n ≤ R) (x y : Pos m) (hx : x ∈ F) (he : close n x y) : y ∈ A := by
    induction n generalizing y with
    | zero =>
      have eq : x = y := by
        unfold close at he
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      exact eq ▸ (mem_inter.mp (hi hx)).1
    | succ n ih =>
      have he' : y ∈ zone R F := zone_mem.mpr ⟨x,hx,by unfold close at *; omega⟩
      unfold close at he
      obtain ⟨i,h1,h2,h3,h4⟩ := approach (n := n) x.1 y.1 (by omega) (by omega)
      obtain ⟨j,g1,g2,g3,g4⟩ := approach (n := n) x.2 y.2 (by omega) (by omega)
      exact hc _ (ih (by omega) (i,j) ⟨h1,h2,g1,g2⟩) y he' ⟨h4,h3,g4,g3⟩
  intro v hv
  obtain ⟨x,hx,he⟩ := zone_mem.mp hv
  exact go R le_rfl x v hx he

theorem Joined.project (hj : Joined u F) (hL : 0 < L) :
    Joined (tile L u) (F.image (tile L)) := by
  refine ⟨mem_image_of_mem _ hj.1,?_⟩
  intro A _ ha hc
  have hi : F ⊆ F.filter (fun x => tile L x ∈ A) :=
    hj.2 _ (filter_subset _ _) (mem_filter.mpr ⟨hj.1,ha⟩) (fun _ hx _ hy h =>
      mem_filter.mpr ⟨hy,hc _ (mem_filter.mp hx).2 _ (mem_image_of_mem _ hy) (adjacent_tiles hL h)⟩)
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact (mem_filter.mp (hi hx)).2

def rim (m L : ℕ) := (zone (4*L+4) (skeleton m)).image (tile L)

theorem rim_joined (m : ℕ) (hL : 0 < L) : Joined (tile L (root m)) (rim m L) :=
  ((connected_rim m).widen _).project hL

theorem rim_covers (m L : ℕ) : (zone (2*L) (frame m)).image (tile L) ⊆ rim m L := by
  refine image_subset_image ?_
  intro a ha
  obtain ⟨x,hx,he⟩ := zone_mem.mp ha
  exact zone_mem.mpr ⟨x,mem_union_left _ hx,by unfold close at *; omega⟩

end
end RenewalQEC.Distance.Surface.Square.Boxes
