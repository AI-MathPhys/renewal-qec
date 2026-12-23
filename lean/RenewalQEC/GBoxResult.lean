import RenewalQEC.GBoxRim

/-! # D.4. Explicit frame size and the box inequality on every physical patch -/
namespace RenewalQEC.Distance.Surface.Square.Boxes
noncomputable section
open Finset Real
open scoped Classical
variable {m L k n s : ℕ} {F S : Finset (Pos m)} {u v : Pos m} {z : Pair m}

def index (L : ℕ) (i : Axis m) : Axis m := ⟨i.val/L,(Nat.div_le_self _ _).trans_lt i.isLt⟩

theorem indices (m L : ℕ) :
    (univ.image (index (m := m) L)).card ≤ 2*m/L+1 := by
  refine (card_le_card_of_injOn (t := range (2*m/L+1)) Fin.val ?_
    Fin.val_injective.injOn).trans (card_range _).le
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ j.isLt)))

theorem axes (m L : ℕ) :
    ((skeleton m).image (tile L)).card ≤ 5*(2*m/L+1) := by
  let I := univ.image (index (m := m) L)
  have row (i : Axis m) :
      ((univ.image (fun j => (i,j))).image (tile L)).card ≤ 2*m/L+1 := by
    refine (card_le_card (t := I.image (fun j => (index L i,j))) ?_).trans
      (card_image_le.trans (indices m L))
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ j),rfl⟩
  have col (j : Axis m) :
      ((univ.image (fun i => (i,j))).image (tile L)).card ≤ 2*m/L+1 := by
    refine (card_le_card (t := I.image (fun i => (i,index L j))) ?_).trans
      (card_image_le.trans (indices m L))
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ i),rfl⟩
  simp only [skeleton,frame,image_union]
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (row 0) (col (center m))))
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (col 0) (col (bottom m)))) (row (bottom m))))).trans ?_)
  omega

theorem rim_size (m : ℕ) (hL : 4 ≤ L) : (rim m L).card ≤ 605*(2*m/L+1) := by
  have h1 {a b : ℕ} (h : a ≤ b+(4*L+4)) : a/L ≤ b/L+5 := by
    have hh : a/L ≤ (b+L*5)/L := Nat.div_le_div_right (show a ≤ b+L*5 by omega)
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < L)] at hh
    exact hh
  have hs : rim m L ⊆ zone 5 ((skeleton m).image (tile L)) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb,he⟩ := zone_mem.mp hx
    exact zone_mem.mpr ⟨_,mem_image_of_mem _ hb, h1 he.1,h1 he.2.1,h1 he.2.2.1,h1 he.2.2.2⟩
  exact (card_le_card hs).trans ((zone_count _ _).trans
    ((Nat.mul_le_mul_right _ (axes m L)).trans (by omega)))

theorem patch_tail {p v w q r t : ℝ} (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hh : bulk p r < 1/2) (hL : 4 ≤ L)
    (hs : (rim m L).card ≤ s) :
    (∑ z : Out m × Pair m, if s ≤ (added L (rim m L) (coupled z.2)).card then
      tiltMass m p v w q r t z else 0) ≤
      2*exp (2*bound v w r*(↑(2*m+1:ℕ)))*8^(4*s)*
        (100*(L:ℝ)^2*(rho p r)^L)^((s+63)/64) :=
  coupled_tail h hw ht hh (by omega) (rim_covers m L) (rim_joined m (by omega)) hs

end
end RenewalQEC.Distance.Surface.Square.Boxes
