import RenewalQEC.GPacking

/-! # G.5. Finite path families indexed independently of the histories -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m L k : ℕ} {s : Pair m}

def roots (m L k : ℕ) :=
  ((tours (2*L+1) (root m) (4*side m+2*k)).image (fun S => S \ frame m)).filter
    (fun T => T.card = k)

theorem roots_count (m L k : ℕ) : (roots m L k).card ≤
    ((4*L+3)^2)^(4*side m+2*k) := by
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [show 4*L+3 = 2*(2*L+1)+1 by omega]
  exact tour_count _ _ _

theorem roots_cover (hc : ∀ a, differs s a → Linked s a)
    (hd : (2*side m+k)*(4*L+1)^2 < disagreements s) :
    ∃ S ∈ roots m L k, packed s L S := by
  obtain ⟨S,hS,hp,ht⟩ := packing hc hd
  refine ⟨S,mem_filter.mpr ⟨mem_image.mpr ⟨_,ht,?_⟩,hS⟩,hp⟩
  ext v
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,(hp.1 v h).2.2⟩⟩

def assemble (x : Fin k → Fin L → Pos m) (j : Fin (L*k)) :=
  let p := (finProdFinEquiv (m := L) (n := k)).symm j
  x p.2 p.1

def menuAt (L k : ℕ) (S : Finset (Pos m)) : Finset (Fin (L*k) → Pos m) :=
  if h : S.card = k then
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans h)).symm
    (Fintype.piFinset (fun i : Fin k => trails (e i).val none L)).image assemble
  else ∅

theorem menu_count (L k : ℕ) (S : Finset (Pos m)) :
    (menuAt L k S).card ≤ (2*3^L)^k := by
  unfold menuAt
  split
  · refine card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => trail_count _ L)).trans ?_
    simp
  · simp

theorem assemble_inj {S : Finset (Pos m)} (hp : packed s L S)
    (e : Fin k ≃ S) (x : Fin k → Fin L → Pos m) (hi : ∀ i, Function.Injective (x i))
    (hx : ∀ i j, close L (e i).val (x i j)) : Function.Injective (assemble x) := by
  suffices hg : Function.Injective (fun p : Fin L × Fin k => x p.2 p.1) from
    hg.comp finProdFinEquiv.symm.injective
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  change x i a = x j b at he
  have hc := hx i a
  rw [he] at hc
  have hh := close_add hc (close_symm (hx j b))
  rw [← two_mul] at hh
  have he' := e.injective (Subtype.ext (hp.2 _ (e i).property _ (e j).property hh))
  subst j
  rw [hi i he]

theorem assembled {S : Finset (Pos m)} (h : S.card = k) (hp : packed s L S) :
    ∃ x ∈ menuAt L k S, Function.Injective x ∧
      ∀ j, (x j).2 ≠ center m ∧ differs s (x j) := by
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans h)).symm
  have h1 (i : Fin k) := hp.1 _ (e i).property
  choose x h2 h3 h4 using
    fun i => witness s L _ (h1 i).1 (h1 i).2.1
  rw [menuAt,dif_pos h]
  refine ⟨assemble x,mem_image.mpr ⟨x,Fintype.mem_piFinset.mpr h2,rfl⟩,
    assemble_inj hp e x h3 (fun i j => (h4 i j).2.2),?_⟩
  intro j
  let z := (finProdFinEquiv (m := L) (n := k)).symm j
  exact ⟨(h4 z.2 z.1).2.1,(h4 z.2 z.1).1⟩

end
end RenewalQEC.Distance.Surface.Square
