import RenewalQEC.GBoxFamily

/-! # D.4. The probability estimate with the stated constants for physical boxes -/
namespace RenewalQEC.Distance.Surface.Square.Boxes
noncomputable section
open Finset Real
open scoped Classical
variable {m L k n s : ℕ} {F S : Finset (Pos m)} {u v : Pos m} {z : Pair m}

theorem family_cover (hL : 0 < L) (hf : (zone (2*L) (frame m)).image (tile L) ⊆ F)
    (hj : Joined u F) (hc : ∀ a, differs z a → Linked z a) (hs : s ≤ (added L F z).card) :
    ∃ x : ↥(family F u L s), ∀ j, differs z (x.val j) := by
  have hf' : (frame m).image (tile L) ⊆ F := image_subset_image
    (fun a ha => zone_mem.mpr ⟨_,ha,close_self _ _⟩) |>.trans hf
  obtain ⟨T,ht,he,hw⟩ := box_prefix hL hf' hj hc hs
  have ht' : T ∈ sets F u s := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨_,hw,?_⟩,he⟩
    ext a
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,(mem_sdiff.mp (ht h)).2⟩⟩
  obtain ⟨R,hR,hr,hp⟩ := choose_starts hL hf hc ht
  rw [he] at hr
  obtain ⟨x,hx,hi,hb⟩ := assembled hr hp
  exact ⟨⟨x,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,ht',mem_biUnion.mpr ⟨_,hR,hx⟩⟩,
    hi,fun j => (hb j).1⟩⟩,fun j => (hb j).2⟩

/-- The frame may be any connected set containing all boxes within 2L of
the top or central column. Extra boxes, including the outer rim, are allowed. -/
theorem coupled_tail {p v w q r t : ℝ} (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hh : bulk p r < 1/2) (hL : 0 < L)
    (hf : (zone (2*L) (frame m)).image (tile L) ⊆ F) (hj : Joined u F) (hs : F.card ≤ s) :
    (∑ z : Out m × Pair m, if s ≤ (added L F (coupled z.2)).card then
      tiltMass m p v w q r t z else 0) ≤
      2*exp (2*bound v w r*(↑(2*m+1:ℕ)))*8^(4*s)*
        (100*(L:ℝ)^2*(rho p r)^L)^((s+63)/64) := by
  refine square_P6 (s := s) (L := L) (k := count s) h hw ht hh
    (fun i : ↥(family F u L s) => i.val) (fun i => (mem_filter.mp i.property).2.1)
    (fun i => (mem_filter.mp i.property).2.2)
    (fun z => s ≤ (added L F z).card) (fun _ hc he => family_cover hL hf hj hc he) ?_
  rw [Fintype.card_coe]
  exact_mod_cast family_count hL hs u

end
end RenewalQEC.Distance.Surface.Square.Boxes
