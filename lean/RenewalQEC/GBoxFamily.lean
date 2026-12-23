import RenewalQEC.GBoxWalk

/-! # D.4. Deterministic path lists indexed by the tour of the selected prefix -/
namespace RenewalQEC.Distance.Surface.Square.Boxes
noncomputable section
open Finset Real
open scoped Classical
variable {m L k n s : ℕ} {F S : Finset (Pos m)} {u v : Pos m} {z : Pair m}

/-- Selected boxes are fixed before seeing a configuration with this prefix. -/
def picks (T : Finset (Pos m)) := (select T).choose

def allStarts (L : ℕ) (T : Finset (Pos m)) : Finset (Finset (Pos m)) :=
  (Fintype.piFinset (fun b : ↥T => cell L b.val)).image (fun f => univ.image f)

theorem starts_count (hL : 0 < L) (T : Finset (Pos m)) :
    (allStarts L T).card ≤ (L^2)^T.card := by
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => area hL _)).trans ?_
  simp

theorem choose_starts (hL : 0 < L) (hf : (zone (2*L) (frame m)).image (tile L) ⊆ F)
    (hc : ∀ a, differs z a → Linked z a) (hs : S ⊆ added L F z) :
    ∃ R ∈ allStarts L (picks S), R.card = count S.card ∧ packed z L R := by
  obtain ⟨h1,h2,h3⟩ := (select S).choose_spec
  have h (b : ↥(picks S)) : ∃ a : Pos m, differs z a ∧ tile L a = b.val ∧
      a ∉ zone (2*L) (frame m) := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp (hs (h1 b.property))
    obtain ⟨a,ha,he⟩ := mem_image.mp hu
    exact ⟨a,(mem_filter.mp ha).2,he,fun hn => hv (hf (mem_image.mpr ⟨a,hn,he⟩))⟩
  choose f h4 h5 h6 using h
  have hi : Function.Injective f := fun a b he => Subtype.ext
    ((h5 a).symm.trans ((congrArg _ he).trans (h5 b)))
  refine ⟨univ.image f,mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr
    (fun b => mem_filter.mpr ⟨mem_univ _,h5 b⟩),rfl⟩,?_,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
    exact h2
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨hc _ (h4 i),far_rank (Subset.refl _) (hc _ (h4 i)) (h6 i),
      fun hm => h6 i (zone_mem.mpr ⟨_,hm,close_self _ _⟩)⟩
  intro a ha b hb he
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have ht := nearby hL he
  rw [h5,h5] at ht
  exact congrArg f (Subtype.ext (separate ht (h3 _ i.property _ j.property)))

def sets (F : Finset (Pos m)) (u : Pos m) (s : ℕ) :=
  ((walk u (2*(F.card-1)+2*s)).image (fun T => T \ F)).filter (fun T => T.card = s)

theorem sets_count (hs : F.card ≤ s) (u : Pos m) : (sets F u s).card ≤ 8^(4*s) :=
  (card_filter_le _ _).trans (card_image_le.trans ((walk_count _ _).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))))

def family (F : Finset (Pos m)) (u : Pos m) (L s : ℕ) :=
  (((sets F u s).biUnion fun S => (allStarts L (picks S)).biUnion
    (menuAt L (count s))).filter fun x => Function.Injective x ∧ ∀ j, (x j).2 ≠ center m)

theorem family_count (hL : 0 < L) (hs : F.card ≤ s) (u : Pos m) :
    (family F u L s).card ≤ 8^(4*s)*(100*L^2*3^L)^count s := by
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  trans ∑ _S ∈ sets F u s, (100*L^2*3^L)^count s
  · refine sum_le_sum fun S hS => card_biUnion_le.trans
      ((sum_le_sum fun T _ => menu_count L (count s) T).trans ?_)
    rw [sum_const,smul_eq_mul]
    refine (Nat.mul_le_mul_right _ (starts_count hL (picks S))).trans ?_
    have he : (picks S).card = count s := (select S).choose_spec.2.1.trans
      (congrArg count (mem_filter.mp hS).2)
    rw [he,← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (L^2*3^L)]) _
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (sets_count hs u)

end
end RenewalQEC.Distance.Surface.Square.Boxes
