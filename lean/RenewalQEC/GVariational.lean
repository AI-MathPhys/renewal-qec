import RenewalQEC.GMenu
import RenewalQEC.GBlock

/-! # G.5. Passing to the variational limit under block comparison bounds

The inputs are a one-block lower comparison, a sparse-cut upper bound
and a finite-menu embedding. They must be supplied by a lattice model. -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Filter Topology Finset

theorem P4 {I : Type} {g : I → ℝ} {G : ℝ} (h : IsLUB (Set.range g) G)
    {a e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, a n ≤ G+e n)
    (hl : ∀ i, ∀ b < g i, ∀ᶠ n in atTop, b < a n) :
    Tendsto a atTop (𝓝 G) := by
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨_,⟨i,rfl⟩,hi⟩ := h.exists_between hb
    exact hl i b hi.1
  · filter_upwards [hu,he.eventually_lt_const (sub_pos.mpr hb)] with n hn he'
    linarith

theorem menu {I : Type} (g : I → ℝ → ℝ) {b : ℝ} (hc : ∀ i, ContinuousOn (g i) rangeT)
    (hx : ∀ i, ConvexOn ℝ rangeT (g i)) (h : ∀ t ∈ rangeT, ∃ i, b < g i t) :
    ∃ S : Finset I, ∃ p ∈ stdSimplex ℝ S, ∀ t ∈ rangeT,
      b < ∑ i : S, p i*g i.val t := by
  classical
  let U (i : I) := {t : rangeT | b < g i t.val}
  have ho (i) : IsOpen (U i) :=
    isOpen_lt continuous_const (continuousOn_iff_continuous_restrict.mp (hc i))
  have hh : (Set.univ : Set rangeT) ⊆ ⋃ i, U i := by
    intro t _
    obtain ⟨i,hi⟩ := h t t.property
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hk : IsCompact rangeT := isCompact_Icc
  letI : CompactSpace rangeT := isCompact_iff_compactSpace.mp hk
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hh
  have hs (t) (ht : t ∈ rangeT) : ∃ i : S, b < g i.val t := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ (⟨t,ht⟩ : rangeT)))
    obtain ⟨h',hh'⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i,h'⟩,hh'⟩
  letI : Nonempty S := (hs 0 ⟨le_rfl,zero_le_one⟩).nonempty
  let f := fun i : S => g i.val
  obtain ⟨p,hp,t,ht,_,hm,he⟩ := P8 f (fun i => hc _) (fun i => hx _)
  obtain ⟨i,hi⟩ := hs t ht
  have hl : b < envelope f t := hi.trans_le (le_sup' (fun j => f j t) (mem_univ i))
  exact ⟨S,p,hp,fun x hxt => (hl.trans_eq he.symm).trans_le (hm hxt)⟩

theorem P3 {I : Type} (g : I → ℝ → ℝ) {F : ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (g i) rangeT) (hx : ∀ i, ConvexOn ℝ rangeT (g i))
    (hs : ∀ t ∈ rangeT, IsLUB (Set.range (fun i => g i t)) (F t))
    {t : ℝ} (_ht : t ∈ rangeT) (hm : IsMinOn F rangeT t)
    {a upper : ℕ → ℝ} (hu : Tendsto upper atTop (𝓝 (F t))) (ha : ∀ n, a n ≤ upper n)
    (embed : ∀ (S : Finset I) (p : S → ℝ), p ∈ stdSimplex ℝ S →
      ∀ b : ℝ, (∀ x ∈ rangeT, b < ∑ i : S, p i*g i.val x) → ∀ᶠ n in atTop, b < a n) :
    Tendsto a atTop (𝓝 (F t)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb =>
    (hu.eventually_lt_const hb).mono (fun n hn => (ha n).trans_lt hn)⟩
  have hl (x) (hxt : x ∈ rangeT) : ∃ i, b < g i x := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (hs x hxt).exists_between (hb.trans_le (hm hxt))
    exact ⟨i,hi.1⟩
  obtain ⟨S,p,hp,h⟩ := menu g hc hx hl
  exact embed S p hp b h

end
end RenewalQEC.Distance.Surface
