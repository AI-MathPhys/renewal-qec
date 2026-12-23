import RenewalQEC.GSpliceWire

/-! # G.5. Charging data pins only on rows outside both runs -/
namespace RenewalQEC.Distance.Surface.Square.Splice
noncomputable section
open Real Finset Match
open scoped Classical
variable {I J : Type} {m n W M : ℕ} (P : Splice I J m n W M)
  (f : Axis m → Bool) (g : Axis n → Bool) (z : Axis W → Bool)
  (a : Vector3 m) (b : Vector3 n)

def freeRows := P.D.capRows ∩ P.E.capRows

def estimate :=
  P.freeRows.card*(2*W+1) + (P.D.joins.card*(m+1)*2 + P.E.joins.card*(n+1)*2)

theorem project {U L : ℕ} (hu : U ≤ L) (hl : L ≤ M) (j : Axis U) :
    place (hu.trans hl) j ∈ Set.range (place hl) := by
  refine ⟨place hu j,Fin.ext ?_⟩
  simp only [place]; omega

theorem pin_cost (hm : m ≤ W) (hn : n ≤ W)
    (hd : ∀ i, P.A ≤ i → P.D.row i = none)
    (he : ∀ i, i ≤ P.A → P.E.row i = none) :
    (P.wire f g z a b).data.pins ≤ P.freeRows.card*(2*W+1) := by
  let s := P.freeRows ×ˢ (univ : Finset (Axis W))
  let e (u : Axis M × Axis W) := (u.1,place P.fit u.2)
  have hs : s.card = P.freeRows.card*(2*W+1) := by simp [s,Axis]
  rw [← hs]
  refine (card_le_card ?_).trans (card_image_le (s := s) (f := e))
  intro x hx
  have hy : (P.fixRow f g z x).isSome := (mem_filter.mp hx).2
  have hit (hl : P.D.row x.1 = none) (hr : P.E.row x.1 = none)
      (hk : x.2 ∈ Set.range (place P.fit)) : x ∈ s.image e := by
    obtain ⟨j,hj⟩ := hk
    exact mem_image.mpr ⟨(x.1,j),mem_product.mpr ⟨mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,mem_filter.mpr ⟨mem_univ _,hr⟩⟩,mem_univ _⟩,
      Prod.ext rfl hj⟩
  unfold fixRow at hy
  split at hy
  · rename_i hx
    refine hit (hd _ hx.ge) (he _ hx.le) ?_
    by_contra hk
    rw [missing hk] at hy
    contradiction
  split at hy
  · rename_i hh
    have hi : x.1 ≤ P.A := of_decide_eq_true hh
    unfold Plan.hold at hy
    split at hy
    · rename_i j hj hk
      exact hit hj (he _ hi) ((locate_spec hk).symm ▸ project hm P.fit j)
    contradiction
  rename_i hh
  have hi : P.A ≤ x.1 := (lt_of_not_ge (fun h => hh (decide_eq_true h))).le
  unfold Plan.hold at hy
  split at hy
  · rename_i j hj hk
    exact hit (hd _ hi) hj ((locate_spec hk).symm ▸ project hn P.fit j)
  contradiction

theorem lock_cost (D : Plan I m M) (v : Vector3 m) :
    (univ.filter (fun u => (D.lock v u).isSome)).card ≤ D.joins.card*(m+1)*2 := by
  let s := (D.joins ×ˢ (univ : Finset (Fin (m+1)))) ×ˢ (univ : Finset (Fin 2))
  let g (u : (Fin (2*M) × Fin (m+1)) × Fin 2) :=
    ((u.1.1,placeGroup D.fits u.1.1.val u.1.2),u.2)
  have he : s.card = D.joins.card * (m+1) * 2 := by simp [s]
  rw [← he]
  refine (card_le_card ?_).trans (card_image_le (s := s) (f := g))
  intro u hu
  have hx := (mem_filter.mp hu).2
  unfold Plan.lock at hx
  split at hx
  · rename_i j hi hj
    exact mem_image.mpr ⟨((u.1.1,j),u.2),mem_product.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,mem_univ _⟩,mem_univ _⟩,
      Prod.ext (Prod.ext rfl (locate_spec hj).symm) rfl⟩
  contradiction

theorem cost (hm : m ≤ W) (hn : n ≤ W)
    (hd : ∀ i, P.A ≤ i → P.D.row i = none)
    (he : ∀ i, i ≤ P.A → P.E.row i = none) :
    (P.wire f g z a b).cost ≤ P.estimate := by
  refine Nat.add_le_add (P.pin_cost f g z a b hm hn hd he) ?_
  refine le_trans ?_ (Nat.add_le_add (lock_cost P.D a) (lock_cost P.E b))
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  have hx' : (P.fixRead a b x).isSome := (mem_filter.mp hx).2
  unfold fixRead at hx'
  split at hx'
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hx'⟩))
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hx'⟩))

end
end RenewalQEC.Distance.Surface.Square.Splice
