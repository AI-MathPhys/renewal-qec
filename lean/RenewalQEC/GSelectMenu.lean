import RenewalQEC.GMenuBound
import RenewalQEC.GTwoMenu

/-! # G.5. Selecting two physical blocks before taking the distance limit -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {p v w q r b c z : ℝ}

theorem convex_cost {g : ℝ → ℝ} (h : ConvexOn ℝ rangeT g) (b c : ℝ) :
    ConvexOn ℝ rangeT (normalized g b c) := by
  refine ⟨h.1,?_⟩
  intro x hx y hy r s hr hs he
  have hh := h.2 hx hy hr hs he
  simp only [normalized,smul_eq_mul] at hh ⊢
  linarith only [hh,congrArg (· * c) he]

theorem select_menu (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (hz : ∀ t ∈ rangeT, z < normalized (ceiling p v w q r) b c t) :
    ∃ T U : Block p v w q r, ∃ s ∈ rangeT, ∀ t ∈ rangeT,
      z < normalized (fun x => s*T.g x+(1-s)*U.g x) b c t := by
  let g (T : Block p v w q r) := normalized T.g b c
  have hc (T) : Continuous (g T) := by
    have ht : Continuous (Block.g T) := T.cont
    unfold g normalized
    fun_prop
  have hs (t) (ht : t ∈ rangeT) : ∃ T, z < g T t := by
    have hl := hz t ht
    unfold normalized at hl
    obtain ⟨_,⟨T,rfl⟩,hu⟩ := (block_lub h hw hh hr ht).exists_between
      (show z+(1-t)*c+t*b < ceiling p v w q r t by linarith)
    exact ⟨T,by unfold g normalized; linarith [hu.1]⟩
  obtain ⟨T,U,s,hs',he⟩ := two_menu hc (fun T => convex_cost T.convex _ _) hs
  refine ⟨T,U,s,hs',?_⟩
  intro t ht
  have hi := he t ht
  unfold g normalized at hi
  unfold normalized
  linarith

end
end RenewalQEC.Distance.Surface.Square
