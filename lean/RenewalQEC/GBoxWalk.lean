import RenewalQEC.GBoxTiles

/-! # D.4. Exact count of rooted connected prefixes without stationary steps -/
namespace RenewalQEC.Distance.Surface.Square.Boxes
noncomputable section
open Finset Real
open scoped Classical
variable {m L k n s : ℕ} {F S : Finset (Pos m)} {u v : Pos m} {z : Pair m}

def neighbors (u : Pos m) := (box 1 u).erase u

theorem degree (u : Pos m) : (neighbors u).card ≤ 8 := by
  rw [neighbors,card_erase_of_mem (box_mem.mpr (close_self _ _))]
  have h := box_count 1 u
  omega

def walk (u : Pos m) : ℕ → Finset (Finset (Pos m))
  | 0 => {{u}}
  | k+1 => (neighbors u).biUnion fun v => (walk v k).image (insert u)

theorem step (he : v ≠ u) (h : close 1 u v) (ht : S ∈ walk v n) :
    insert u S ∈ walk u (n+1) := by
  rw [walk]
  exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨he,box_mem.mpr h⟩,mem_image.mpr ⟨S,ht,rfl⟩⟩

theorem origin (h : S ∈ walk u n) : u ∈ S := by
  cases n with
  | zero => simp [walk] at h; simp [h]
  | succ n =>
    rw [walk] at h
    obtain ⟨v,_,he⟩ := mem_biUnion.mp h
    obtain ⟨T,_,rfl⟩ := mem_image.mp he
    exact mem_insert_self _ _

theorem detour {w : Pos m} (hne : w ∉ S) (ht : S ∈ walk u n) (hv : v ∈ S) (hc : close 1 v w) :
    insert w S ∈ walk u (n+2) := by
  induction n generalizing S u with
  | zero =>
    simp [walk] at ht
    subst S
    obtain rfl := mem_singleton.mp hv
    have hn : w ≠ v := fun e => hne (e.symm ▸ hv)
    have hh := step hn hc (step (Ne.symm hn) (close_symm hc)
      (show ({v} : Finset _) ∈ walk v 0 by simp [walk]))
    simpa [Finset.insert_comm] using hh
  | succ n ih =>
    by_cases he : v = u
    · subst v
      have hn : w ≠ u := fun e => hne (e.symm ▸ hv)
      have hh := step hn hc (step (Ne.symm hn) (close_symm hc) ht)
      rwa [Finset.insert_comm,insert_eq_of_mem hv] at hh
    rw [walk] at ht
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp ht
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    have h' := ih (fun hw => hne (mem_insert_of_mem hw)) hT ((mem_insert.mp hv).resolve_left he)
    rw [Finset.insert_comm]
    exact step (mem_erase.mp ha).1 (box_mem.mp (mem_erase.mp ha).2) h'

theorem walk_count (n : ℕ) (u : Pos m) : (walk u n).card ≤ 8^n := by
  induction n generalizing u with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    refine card_biUnion_le.trans ((sum_le_sum fun v _ => card_image_le.trans (ih v)).trans ?_)
    rw [sum_const,smul_eq_mul,pow_succ' _ n]
    exact Nat.mul_le_mul_right _ (degree u)

/-- Any connected frame with one specified root. -/
def Joined (u : Pos m) (F : Finset (Pos m)) :=
  u ∈ F ∧ ∀ A ⊆ F, u ∈ A → (∀ a ∈ A, ∀ b ∈ F, close 1 a b → b ∈ A) → F ⊆ A

theorem traverse (h : Joined u F) : F ∈ walk u (2*(F.card-1)) := by
  have grow (i : ℕ) (hi : i < F.card) : ∃ A ∈ walk u (2*i), A ⊆ F ∧ A.card = i+1 := by
    induction i with
    | zero => exact ⟨{u},by simp [walk],singleton_subset_iff.mpr h.1,by simp⟩
    | succ i ih =>
      obtain ⟨A,ha,hf,he⟩ := ih (by omega)
      have hn : ¬∀ a ∈ A, ∀ b ∈ F, close 1 a b → b ∈ A := by
        intro hc
        have hh := card_le_card (h.2 A hf (origin ha) hc)
        omega
      push Not at hn
      obtain ⟨a,h1,b,h2,h3,h4⟩ := hn
      rw [Nat.mul_succ]
      exact ⟨insert b A,detour h4 ha h1 h3,insert_subset h2 hf,
        by rw [card_insert_of_notMem h4,he]⟩
  have hp := card_pos.mpr (show F.Nonempty from ⟨_,h.1⟩)
  obtain ⟨A,ha,hf,he⟩ := grow (F.card-1) (by omega)
  exact (eq_of_subset_of_card_le hf (by omega) : A = F) ▸ ha

def added (L : ℕ) (F : Finset (Pos m)) (z : Pair m) :=
  ((univ.filter (differs z)).image (tile L)) \ F

theorem box_prefix (hL : 0 < L) (hf : (frame m).image (tile L) ⊆ F)
    (hj : Joined u F) (hc : ∀ a, differs z a → Linked z a) (hs : s ≤ (added L F z).card) :
    ∃ T ⊆ added L F z, T.card = s ∧ T ∪ F ∈ walk u (2*(F.card-1)+2*s) := by
  induction s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simpa using traverse hj⟩
  | succ s ih =>
    obtain ⟨T,ht,he,hw⟩ := ih (by omega)
    have hn : ¬∀ a ∈ T ∪ F, ∀ b ∈ added L F z, close 1 a b → b ∈ T ∪ F := by
      intro hg
      have hl (x : Pos m) (hx : Linked z x) : tile L x ∈ T ∪ F := by
        induction hx with
        | seed h _ => exact mem_union_right _ (hf (mem_image_of_mem _ (frame_mem.mpr h)))
        | @next x y g _ ha hb hd h1 =>
          by_cases hy : tile L y ∈ F
          · exact mem_union_right _ hy
          exact hg _ h1 _ (mem_sdiff.mpr ⟨mem_image_of_mem _
            (mem_filter.mpr ⟨mem_univ _,hd⟩),hy⟩) (adjacent_tiles hL (near_gate ha hb))
      have ht' : added L F z ⊆ T := by
        intro a ha
        obtain ⟨hi,hf'⟩ := mem_sdiff.mp ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact (mem_union.mp (hl x (hc x (mem_filter.mp hx).2))).resolve_right hf'
      have := card_le_card ht'
      omega
    push Not at hn
    obtain ⟨a,h1,b,h2,h3,h4⟩ := hn
    refine ⟨insert b T,insert_subset h2 ht,?_,?_⟩
    · rw [card_insert_of_notMem (fun h => h4 (mem_union_left _ h)),he]
    · rw [insert_union,Nat.mul_succ,← Nat.add_assoc]
      exact detour h4 hw h1 h3

end
end RenewalQEC.Distance.Surface.Square.Boxes
