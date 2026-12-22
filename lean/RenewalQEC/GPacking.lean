import RenewalQEC.GFrameTour

/-! # G.5. Extraction of separated roots at linear disagreement cost -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m L k : ℕ} {s : Pair m}

def packed (s : Pair m) (L : ℕ) (S : Finset (Pos m)) :=
  (∀ u ∈ S, Linked s u ∧ L < rank s u ∧ u ∉ frame m) ∧
    ∀ u ∈ S, ∀ v ∈ S, close (2*L) u v → u = v

theorem volume (s : Pair m) :
    disagreements s = (univ.filter fun u : Pos m => s.1.1 u ≠ s.2.1 u).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  have he : (univ.filter fun u : Pos m => s.1.1 u ≠ s.2.1 u).filter (fun u => u.1 = i) =
      (sites s i).image (fun j => (i,j)) := by
    ext ⟨a,b⟩
    by_cases h : a = i
    · subst a; simp [sites]
    · simp [h,Ne.symm h]
  rw [he,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]

theorem expand_roots (hc : ∀ a, differs s a → Linked s a)
    {S : Finset (Pos m)} (h : packed s L S)
    (hd : (2*side m+S.card)*(4*L+1)^2 < disagreements s) :
    ∃ u, u ∉ S ∧ packed s L (insert u S) ∧ u ∈ zone (2*L+1) (S ∪ frame m) := by
  classical
  let F := S ∪ frame m
  have hf : frame m ⊆ F := subset_union_right
  have hs : S ⊆ F := subset_union_left
  have hn : F.card ≤ 2*side m + S.card := (card_union_le _ _).trans
    (by have := frame_size m; omega)
  have he : ¬(univ.filter fun u : Pos m => s.1.1 u ≠ s.2.1 u) ⊆ zone (2*L) F := by
    intro hu
    refine (not_le.mpr hd) ?_
    rw [volume]
    refine (card_le_card hu).trans ((zone_count _ _).trans ?_)
    rw [show 2*(2*L)+1 = 4*L+1 by omega]
    exact Nat.mul_le_mul_right _ hn
  obtain ⟨v,hv,hout⟩ := not_subset.mp he
  obtain ⟨u,hu,ho,hl⟩ := linked_outside hf (hc v (mem_filter.mp hv).2) hout
  have hx (w) (hw : w ∈ F) (hh : close (2*L) w u) : False :=
    ho (zone_mem.mpr ⟨w,hw,hh⟩)
  have hu' : u ∉ F := fun hp => hx u hp (close_self _ _)
  refine ⟨u,fun hp => hu' (hs hp),⟨?_,?_⟩,hu⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨hl,far_rank hf hl ho,fun hp => hu' (hf hp)⟩
    exact h.1 a ha
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · rfl
    · exact False.elim (hx b (hs hb') (close_symm hab))
    · exact False.elim (hx a (hs ha') hab)
    · exact h.2 a ha' b hb' hab

theorem packing (hc : ∀ a, differs s a → Linked s a)
    (hd : (2*side m+k)*(4*L+1)^2 < disagreements s) :
    ∃ S : Finset (Pos m), S.card = k ∧ packed s L S ∧
      S ∪ frame m ∈ tours (2*L+1) (root m) (4*side m+2*k) := by
  induction k with
  | zero =>
    exact ⟨∅,rfl,by simp [packed],by simpa using tour_frame m (R := 2*L+1) (by omega)⟩
  | succ k ih =>
    have hk := lt_of_le_of_lt
      (Nat.mul_le_mul_right ((4*L+1)^2) (show 2*side m+k ≤ 2*side m+(k+1) by omega)) hd
    obtain ⟨S,hS,hp,ht⟩ := ih hk
    obtain ⟨u,hu,hx,he⟩ := expand_roots hc hp (hS.symm ▸ hk)
    obtain ⟨v,hv,hc'⟩ := zone_mem.mp he
    refine ⟨insert u S,by rw [card_insert_of_notMem hu,hS],hx,?_⟩
    rw [insert_union, Nat.mul_succ 2 k,← add_assoc]
    exact detour ht hv hc'

end
end RenewalQEC.Distance.Surface.Square
