import RenewalQEC.GScoreCount
import RenewalQEC.GNuChange

/-! # G.2. The score perturbation with the stated normalized fluctuation -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}


def price (p e : ℝ) := (1+4*factor p e)*(2*(p/e))

theorem perturbation (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t : Bool)
    (z : Words d) (hd : 0 < d) :
    let U := fluct (P.nu Q t) z / √(d:ℝ)
    |total (P.contrast t) z-total (Q.contrast t) z| ≤
      price p e * (√(d:ℝ)*|x| *U+d*x^2) := by
  intro U
  have hp := P.hp
  have he := h.eps
  have hf : 0 ≤ factor p e := by unfold factor Box.scaleCost Box.quadCost; positivity
  have hh : 0 ≤ fluct (P.nu Q t) z := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : √(d:ℝ)*|x| *U = fluct (P.nu Q t) z*|x| := by
    unfold U; field_simp
  rw [h1]
  have h2 := (fluct_center (P.sym t) (P.nu Q t) z).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (l1_change h k hn t) (Nat.cast_nonneg _)) _)
  refine (difference h k hn t z).trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_)
  unfold price
  rw [← sq_abs x]
  linarith only [show 0 ≤ 4*factor p e*(2*(p/e))*fluct (P.nu Q t) z*|x| by positivity,
    show 0 ≤ 2*(p/e)*(d:ℝ)*|x|^2 by positivity]

theorem uniform_perturbation (G : Model K p) {J : Set ℝ} (hc : IsCompact J)
    (hj : J ⊆ Set.Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃m : ℕ⦄ (hd : (K:ℝ)+1 < 2^(2*m+1)),
      ∀ v, ∀ hv : v ∈ J, ∀ w, ∀ hw : w ∈ J, ∀ t : Bool, ∀ d : ℕ, 0 < d →
      let P := G.law hd (hj hv)
      let Q := G.law hd (hj hw)
      ∀ z : Words d, let U := fluct (P.nu Q t) z / √(d:ℝ)
      |total (P.contrast t) z-total (Q.contrast t) z| ≤
        C * (√(d:ℝ)*|v-w| *U+d*(v-w)^2) := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨e,he,_,hb⟩ := G.compact_box hc hj hne
  have hp := G.hp
  refine ⟨price p e,by unfold price factor Box.scaleCost Box.quadCost; positivity,?_⟩
  intro m hd v hv w hw t d hd' P Q z
  exact perturbation (hb hd v hv) (hb hd w hw) (physical G hd (hj hv) (hj hw)) t z hd'

end
end RenewalQEC.Distance.SuppG.Margin
