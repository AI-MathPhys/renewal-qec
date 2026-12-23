import RenewalQEC.GZLimit

/-! # G.5. Two block types suffice on the one-dimensional tilt interval -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset
variable {I : Type} {g : I → ℝ → ℝ} {b : ℝ}

theorem two_cover (hc : ∀ i, Continuous (g i)) (hx : ∀ i, ConvexOn ℝ rangeT (g i))
    (h : ∀ t ∈ rangeT, ∃ i, b < g i t) :
    ∃ i j, ∀ t ∈ rangeT, b < g i t ∨ b < g j t := by
  by_contra! hn
  let S (i) := {x ∈ rangeT | g i x ≤ b}
  have hk (i) : IsCompact (S i) := isCompact_Icc.inter_right (isClosed_le (hc i) continuous_const)
  have he (i) : (S i).Nonempty := by
    obtain ⟨x,ht,hi,_⟩ := hn i i
    exact ⟨x,ht,hi⟩
  choose a ha using fun i => (hk i).exists_isLeast (he i)
  obtain ⟨k,_⟩ := h 0 ⟨le_rfl,zero_le_one⟩
  have hb : BddAbove (Set.range a) := ⟨1,Set.forall_mem_range.mpr fun i => (ha i).1.1.2⟩
  have hs (j) : sSup (Set.range a) ∈ S j := by
    obtain ⟨u,hu⟩ := (hk j).exists_isGreatest (he j)
    have hl := le_csSup hb (Set.mem_range_self j)
    have hr : sSup (Set.range a) ≤ u := by
      refine csSup_le ⟨a k,Set.mem_range_self k⟩ ?_
      rintro _ ⟨i,rfl⟩
      obtain ⟨t,ht,hi,hj⟩ := hn i j
      exact ((ha i).2 (show t ∈ S i from ⟨ht,hi⟩)).trans (hu.2 ⟨ht,hj⟩)
    exact ((hx j).convex_le b).ordConnected.out (ha j).1 hu.1 ⟨hl,hr⟩
  obtain ⟨i,hi⟩ := h _ (hs k).1
  exact hi.not_ge (hs i).2

theorem two_menu (hc : ∀ i, Continuous (g i)) (hx : ∀ i, ConvexOn ℝ rangeT (g i))
    (h : ∀ t ∈ rangeT, ∃ i, b < g i t) :
    ∃ i j, ∃ s ∈ rangeT, ∀ t ∈ rangeT, b < s*g i t+(1-s)*g j t := by
  obtain ⟨i,j,hij⟩ := two_cover hc hx h
  let a (k : Bool) := if k then j else i
  let f (k) := g (a k)
  obtain ⟨p,hp,t,ht,_,hm,he⟩ := P8 f (fun k => (hc (a k)).continuousOn) (fun k => hx _)
  have hb : b < envelope f t := by
    rcases hij t ht with h'|h'
    · exact h'.trans_le (le_sup' (fun k => f k t) (mem_univ false))
    exact h'.trans_le (le_sup' (fun k => f k t) (mem_univ true))
  have hv := hp.2
  rw [Fintype.sum_bool] at hv
  refine ⟨i,j,p false,⟨hp.1 false,by linarith [hp.1 true]⟩,?_⟩
  intro x hx
  have hl : b < profile f x p := (hb.trans_eq he.symm).trans_le (hm hx)
  rw [profile,Fintype.sum_bool] at hl
  rw [show 1-p false = p true by linarith,add_comm]
  exact hl

end
end RenewalQEC.Distance.Surface
