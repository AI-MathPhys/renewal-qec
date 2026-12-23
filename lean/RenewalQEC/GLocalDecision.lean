import RenewalQEC.GSmallWords

/-! # G.2. Local log-score and class-margin bounds on a disagreement -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}


theorem two_masses (P : Law K m p) (t : Bool) (z : EdgeVec m)
    (hn : ¬ ∃ i, ∀ j, z j = i) :
    let y := clean (boundaryHist K z)
    let b := label (boundaryHist K z)
    P.tab y b = wt P.atoms z + wt P.atoms (remaining t true ∘ z) ∧
    P.tab y (!b) = wt P.atoms (toggle t ∘ z) + wt P.atoms (remaining t false ∘ z) := by
  have h0 : ¬ ∃ a, ∀ i, z i = (a,a) := by
    rintro ⟨a,ha⟩; exact hn ⟨(a,a),ha⟩
  refine ⟨P.edge_same z hn,?_⟩
  have hh := P.edge_flip z h0
  dsimp only at hh
  cases t
  · exact hh
  · exact hh.trans (add_comm _ _)

theorem ratio_small {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c ≤ 1/2) (h0 : 0 ≤ c) (hh : a ≤ b+a*c) : log (a/b) ≤ 2*c := by
  have hu := log_le_sub_one_of_pos (div_pos ha hb)
  have hl : a ≤ 2*b := by nlinarith
  exact hu.trans ((sub_le_iff_le_add).mpr ((div_le_iff₀ hb).mpr (by nlinarith)))

theorem loss_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a-b ≤ a*log (a/b) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one,log_div hb.ne' ha.ne'] at h
  rw [log_div ha.ne' hb.ne']
  linarith

theorem disagreement (h : Box e P) (k : Box e Q) (hn : Nearby P Q x)
    (t : Bool) (z : EdgeVec m) (hz : ¬ ∃ i, ∀ j, z j = i)
    (hd : fluct (P.sym t) z ≤ ((2*m+1:ℕ):ℝ)*(e*gapSize/4))
    (hs : 2*(p/e)*|x| ≤ gapSize/4) (hu : small (2*m+1) ≤ 1/2) :
    let y := clean (boundaryHist K z)
    let b := label (boundaryHist K z)
    let n := (↑(2*m+1:ℕ):ℝ)
    let U := fluct (P.nu Q t) z / √n
    Q.tab y b ≤ Q.tab y (!b) →
    total (Q.contrast t) z ≤ 2*small (2*m+1) ∧
    P.tab y b-P.tab y (!b) ≤ wt P.atoms z *
      (price p e * (√n*|x| *U+n*x^2)+3*small (2*m+1)) := by
  intro y b n U hQ
  obtain ⟨h1,h2⟩ := two_masses Q t z hz
  obtain ⟨h3,h4⟩ := two_masses P t z hz
  have hp := (both_products h k hn t true z hd hs).1
  have hq := (both_products h k hn t false z hd hs).2
  have hw : total (Q.contrast t) z ≤ 2*small (2*m+1) := by
    rw [log_ratio]
    refine ratio_small (wt_pos (atom_pos Q) _) (wt_pos (atom_pos Q) _) hu (exp_pos _).le ?_
    have h0 := wt_pos (atom_pos Q) (remaining t true ∘ z)
    change Q.tab (clean (boundaryHist K z)) (label (boundaryHist K z)) ≤
      Q.tab (clean (boundaryHist K z)) (!label (boundaryHist K z)) at hQ
    linarith only [h1,h2,h0,hQ,hq]
  refine ⟨hw,?_⟩
  have hx := (abs_le.mp (perturbation h k hn t z (by omega))).2
  have ht : total (P.contrast t) z ≤ price p e * (√n*|x| *U+n*x^2)+2*small (2*m+1) :=
    by linarith only [hx,hw]
  have ho := wt_pos (atom_pos P) z
  have hl := loss_log ho (wt_pos (atom_pos P) (toggle t ∘ z))
  rw [← log_ratio] at hl
  dsimp only [y,b]
  linarith only [h3,h4,hp,hl,mul_le_mul_of_nonneg_left ht ho.le,
    wt_pos (atom_pos P) (remaining t false ∘ z)]

end
end RenewalQEC.Distance.SuppG.Margin
