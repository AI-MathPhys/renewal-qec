import RenewalQEC.GTours

/-! # G.5. Touring the top row and the center column -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m R : ℕ}

def root (m : ℕ) : Pos m := (0,center m)

theorem root_mem (m : ℕ) : root m ∈ frame m := frame_mem.mpr (.inl rfl)

theorem frame_closed {S : Finset (Pos m)} (hr : 1 ≤ R) (h0 : root m ∈ S)
    (hc : ∀ u ∈ S, ∀ v ∈ frame m, close R u v → v ∈ S) : frame m ⊆ S := by
  have hv (i : Axis m) : (i,center m) ∈ S := by
    induction i using Fin.induction with
    | zero => exact h0
    | succ i hi =>
      exact hc _ hi _ (frame_mem.mpr (.inr rfl)) (by
        simp only [close,Fin.val_castSucc,Fin.val_succ]; omega)
  have ht (j : Axis m) : (0,j) ∈ S := by
    suffices ∀ n : ℕ, ∀ k : Axis m, k.val ≤ m+n → m ≤ k.val+n → ((0,k) : Pos m) ∈ S from
      this (2*m+1) j (by omega) (by omega)
    intro n
    induction n with
    | zero =>
      intro k ha hb
      have he : k = center m := Fin.ext (by simp only [center]; omega)
      rw [he]; exact h0
    | succ n ih =>
      intro k ha hb
      by_cases hk : k.val = m
      · have he : k = center m := Fin.ext hk
        rw [he]; exact h0
      by_cases hh : k.val < m
      · let j' : Axis m := ⟨k.val+1,by omega⟩
        have h := ih j' (by unfold j'; simp only; omega) (by unfold j'; simp only; omega)
        exact hc _ h _ (frame_mem.mpr (.inl rfl)) (by simp only [close,j']; omega)
      let j' : Axis m := ⟨k.val-1,by omega⟩
      have h := ih j' (by unfold j'; simp only; omega) (by unfold j'; simp only; omega)
      exact hc _ h _ (frame_mem.mpr (.inl rfl)) (by simp only [close,j']; omega)
  rintro ⟨i,j⟩ h
  rcases frame_mem.mp h with h|h
  · change i = 0 at h; subst i; exact ht j
  · change j = center m at h; subst j; exact hv i

theorem tour_frame (m : ℕ) (hr : 1 ≤ R) :
    frame m ∈ tours R (root m) (4*side m) := by
  have h (k : ℕ) : ∃ S ∈ tours R (root m) (2*k), S ⊆ frame m ∧
      (S = frame m ∨ k < S.card) := by
    induction k with
    | zero =>
      refine ⟨{root m},by simp [tours],singleton_subset_iff.mpr (root_mem m),.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨S,hs,hf,hn⟩ := ih
      by_cases he : S = frame m
      · exact ⟨S,tour_pad hs (by omega),hf,.inl he⟩
      have hnc : ¬∀ u ∈ S, ∀ v ∈ frame m, close R u v → v ∈ S :=
        fun hc => he (Subset.antisymm hf (frame_closed hr (tour_start hs) hc))
      push Not at hnc
      obtain ⟨u,hu,v,hv,hc,hnv⟩ := hnc
      rw [Nat.mul_succ]
      exact ⟨insert v S,detour hs hu hc,insert_subset hv hf,.inr
        (by rw [card_insert_of_notMem hnv]; exact Nat.succ_lt_succ (hn.resolve_left he))⟩
  obtain ⟨S,hs,hf,hn⟩ := h (2*side m)
  have he := hn.resolve_right (not_lt.mpr ((card_le_card hf).trans (frame_size m)))
  rw [he,show 2*(2*side m) = 4*side m by omega] at hs
  exact hs

end
end RenewalQEC.Distance.Surface.Square
