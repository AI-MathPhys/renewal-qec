import RenewalQEC.GPathCover

/-! # D.4. Lattice boxes, disjoint paths and the 64 colors -/
namespace RenewalQEC.Distance.Surface.Square.Boxes
noncomputable section
open Finset Real
open scoped Classical
variable {m L k n s : ℕ} {F S : Finset (Pos m)} {u v : Pos m} {z : Pair m}

def tile (L : ℕ) (u : Pos m) : Pos m :=
  (⟨u.1.val / L,(Nat.div_le_self _ _).trans_lt u.1.isLt⟩,
   ⟨u.2.val / L,(Nat.div_le_self _ _).trans_lt u.2.isLt⟩)

theorem small_step {a b : ℕ} (hL : 0 < L) (h : a ≤ b+L) :
    a/L ≤ b/L+1 := by
  rw [← Nat.add_div_right _ hL]
  exact Nat.div_le_div_right h

theorem adjacent_tiles (hL : 0 < L) (h : close 1 u v) :
    close 1 (tile L u) (tile L v) := by
  unfold close at h
  exact ⟨small_step hL (a := u.1.val) (b := v.1.val) (by omega),
    small_step hL (a := v.1.val) (b := u.1.val) (by omega),
    small_step hL (a := u.2.val) (b := v.2.val) (by omega),
    small_step hL (a := v.2.val) (b := u.2.val) (by omega)⟩

theorem two_steps {a b : ℕ} (hL : 0 < L) (h : a ≤ b+2*L) :
    a/L ≤ b/L+2 := by
  have h1 := small_step hL (show a ≤ b+L+L by omega)
  rw [Nat.add_div_right _ hL] at h1
  exact h1

theorem nearby (hL : 0 < L) (h : close (2*L) u v) :
    close 2 (tile L u) (tile L v) :=
  ⟨two_steps hL h.1,two_steps hL h.2.1,two_steps hL h.2.2.1,two_steps hL h.2.2.2⟩

def color (u : Pos m) := (u.1.val%8,u.2.val%8)

theorem separate (h : close 2 u v) (he : color u = color v) : u = v := by
  simp only [color,Prod.mk.injEq] at he
  unfold close at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def cell (L : ℕ) (b : Pos m) := univ.filter fun x => tile L x = b

theorem area (hL : 0 < L) (b : Pos m) : (cell L b).card ≤ L^2 := by
  let f (u : Pos m) := (u.1.val%L,u.2.val%L)
  refine (card_le_card_of_injOn (t := range L ×ˢ range L) f ?_ ?_).trans (by simp [sq])
  · exact fun _ _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL),
      mem_range.mpr (Nat.mod_lt _ hL)⟩
  · intro x hx y hy he
    have ht := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    simp only [tile,Prod.mk.injEq,Fin.mk.injEq] at ht
    simp only [f,Prod.mk.injEq] at he
    have eq {a b : ℕ} (hd : a/L = b/L) (hr : a%L = b%L) : a = b := by
      calc
        a = a%L+L*(a/L) := (Nat.mod_add_div _ _).symm
        _ = b := by rw [hd,hr,Nat.mod_add_div]
    exact Prod.ext (Fin.ext (eq ht.1 he.1)) (Fin.ext (eq ht.2 he.2))

def count (s : ℕ) := (s+63)/64

theorem select (S : Finset (Pos m)) :
    ∃ T ⊆ S, T.card = count S.card ∧ ∀ a ∈ T, ∀ b ∈ T, color a = color b := by
  let T := range 8 ×ˢ range 8
  let f := fun c => (S.filter fun x => color x = c).card
  have ht : T.Nonempty := ⟨(0,0),by simp [T]⟩
  obtain ⟨c,hc,hm⟩ := exists_max_image T f ht
  have he := card_eq_sum_card_fiberwise (s := S) (t := T) (f := color)
    (fun x _ => by simp [T,color]; omega)
  have hu : S.card ≤ 64*f c := by
    refine he.trans_le ((sum_le_sum hm).trans_eq ?_)
    simp [T]
  have hb : count S.card ≤ f c := by unfold count; omega
  obtain ⟨B,hB,h⟩ := exists_subset_card_eq hb
  exact ⟨B,hB.trans (filter_subset _ _),h,fun _ ha _ hb =>
    (mem_filter.mp (hB ha)).2.trans (mem_filter.mp (hB hb)).2.symm⟩

end
end RenewalQEC.Distance.Surface.Square.Boxes
