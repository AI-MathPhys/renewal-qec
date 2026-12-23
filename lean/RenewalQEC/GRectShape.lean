import RenewalQEC.GRectP4

/-! # G.5. Every height, both phases and every supported pair of shifts -/
namespace RenewalQEC.Distance.Surface.Square.Rect
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m k : ℕ} {p v w q r t : ℝ}

theorem columns (h : k ≤ m) (x : Axis m) :
    col m k x ↔ x ∈ Set.range (place h) := by
  constructor
  · intro hx
    unfold col at hx
    exact ⟨⟨x.val-(m-k),by omega⟩,Fin.ext (by simp only [place];omega)⟩
  rintro ⟨y,rfl⟩
  simp only [col,place]
  omega

def expand (h : k ≤ m) (i : ℕ) (u : Vector3 k) : Vector3 m :=
  fun j => if he : j ∈ Set.range (placeGroup h i) then u (Classical.choose he)
    else (flat 2 false,false)

theorem expand_at (h : k ≤ m) (i : ℕ) (u : Vector3 k) (j : Fin (k+1)) :
    expand h i u (placeGroup h i j) = u j := by
  have he : placeGroup h i j ∈ Set.range (placeGroup h i) := ⟨j,rfl⟩
  rw [expand,dif_pos he,(placeGroup_inj h i) (Classical.choose_spec he)]

theorem expand_odd (h : k ≤ m) (i : ℕ) {u : Vector3 k} (hu : odd u) :
    odd (expand h i u) := by
  let e := extend (placeGroup h i) (placeGroup_inj h i)
  unfold odd
  rw [← e.prod_comp,Fintype.prod_sum_type]
  have hin (j) : expand h i u (e (.inl j)) = u j := expand_at h i u j
  have hout (j) : expand h i u (e (.inr j)) = (flat 2 false,false) := dif_neg j.property
  simp only [hin,hout,show paritySign false = 1 by rfl,prod_const_one,mul_one]
  exact hu

theorem expand_support (h : k ≤ m) (i : ℕ) (u : Vector3 k) :
    edgeSupport k i (expand h i u) := by
  intro j hj
  have he : j ∈ Set.range (placeGroup h i) := by
    by_contra hn
    exact hj (dif_neg hn)
  obtain ⟨b,rfl⟩ := he
  let y : Axis k := ⟨2*b.val,by omega⟩
  let a := m-k+i%2
  have ha : aligned k m a i := rfl
  refine ⟨place h y,(columns h _).mpr ⟨_,rfl⟩,?_⟩
  rw [place_group h ha]
  have hy : groupAt a y = b := Fin.ext (by simp only [groupAt,y];omega)
  rw [hy]

theorem shape (k n phase : ℕ) (hn : 0 < n) (α β : Vector3 k) (ha : odd α) (hb : odd β) :
    ∃ (m : ℕ) (h : k ≤ m) (c : Choice m),
      c.1.1 ≤ c.1.2 ∧ height c = n ∧ aligned k m c.1.1.val c.1.1.val ∧
      c.1.1.val%2 = phase%2 ∧ odd c.2.1 ∧ odd c.2.2 ∧
      edgeSupport k (low c.1.1) c.2.1 ∧ edgeSupport k c.1.2.val c.2.2 ∧
      (∀ j, c.2.1 (placeGroup h (low c.1.1) j) = α j) ∧
      (∀ j, c.2.2 (placeGroup h c.1.2.val j) = β j) := by
  let m := k+2*n
  have h : k ≤ m := by unfold m;omega
  let a : Axis m := ⟨phase%2,by unfold m;omega⟩
  let b : Axis m := ⟨phase%2+n-1,by unfold m;omega⟩
  refine ⟨m,h,((a,b),expand h (low a) α,expand h b.val β),?_,?_,?_,by simp [a],
    expand_odd h _ ha,expand_odd h _ hb,expand_support _ _ _,expand_support _ _ _,
    expand_at _ _ _,expand_at _ _ _⟩
  · change a.val ≤ b.val; simp only [a,b];omega
  · simp only [height,a,b];omega
  simp only [aligned,m];omega


end
end RenewalQEC.Distance.Surface.Square.Rect
