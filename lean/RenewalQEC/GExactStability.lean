import RenewalQEC.GExactBill
import RenewalQEC.GList

/-! # C.2. Uniform stability, with the exact ratio and no exponential remainder. -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter
variable {K : ℕ} {p : ℝ} {J : Set ℝ}

theorem Model.exact_stability (G : Model K p) (hc : IsCompact J)
    (hj : J ⊆ Set.Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃m : ℕ⦄ (hd : (K:ℝ)+1 < 2^(2*m+1)),
      ∀ v, ∀ hv : v ∈ J, ∀ w, ∀ hw : w ∈ J,
      let P := G.law hd (hj hv)
      let Q := G.law hd (hj hw)
      let d := (2:ℝ)*m+1
      let U := (P.tiltSum Q/P.base)^(2*m+1)
      0 ≤ excess p (design K m p w) v ∧
      excess p (design K m p w) v ≤ C*U*(√d*|v-w|+d*(v-w)^2) ∧
      U ≤ exp (C*d*(v-w)^2) := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨e,he,he',hb⟩ := G.compact_box hc hj hne
  let B := Box.oracleConst e p
  let D := 32+Box.localPrice p e
  let C := max (D/B) (Box.scaleCost p e)
  have hB : 0 < B := Box.const_pos he he' G.hp
  have hD : 0 < D := by unfold D Box.localPrice Box.quadCost; positivity
  have hC : D/B ≤ C := le_max_left _ _
  refine ⟨C,(div_pos hD hB).trans_le hC,?_⟩
  intro m hd v hv w hw
  have hv' := hj hv
  have hw' := hj hw
  let P := G.law hd hv'
  let Q := G.law hd hw'
  let d := (2:ℝ)*m+1
  let L := √((2:ℝ)*m+2)
  let T := √d*|v-w|+d*(v-w)^2
  let a := (P.tiltSum Q)^(2*m+1)
  let b := P.base^(2*m+1)
  let R := bayesRisk P.tab
  have ha : 0 < a := pow_pos (P.tilt_pos Q) _
  have hbb : 0 < b := pow_pos P.base_pos _
  have hr : 0 < R := (top_pos m P.hp P.posA).trans_le (P.floor P.posA le_rfl)
  have hl : 0 < L := by unfold L; positivity
  have hd' : 0 < d := by unfold d; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have h : Box e P := hb hd v hv
  have k : Box e Q := hb hd w hw
  have hu := h.gap_both k (t := v-w)
    (by simp only [P,Q,law,finiteLaw,quietMass]; ring)
    (by simp only [P,Q,law,finiteLaw]; ring)
    (by simp only [P,Q,law,finiteLaw]; ring)
  refine ⟨(G.bounds ⟨hv'.1.le,hv'.2⟩ _).1,?_,?_⟩
  · dsimp only
    rw [div_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (div_pos ha hbb).le) ht)
    by_cases hh : v = w
    · have hz : excess p (design K m p w) v = 0 := by
        rw [hh]; simp [excess,design,optimal_zero]
      rw [hz]
      positivity
    have hs := h.scaled_excess k (abs_pos.mpr (sub_ne_zero.mpr hh)) hu
    let N := risk P.tab (deterministicDecoder Q.opt)-R
    change L*N ≤ D*T*a at hs
    change N/R ≤ D/B*(a/b)*T
    rw [div_mul_div_comm,div_mul_eq_mul_div,div_le_div_iff₀ hr (by positivity)]
    apply le_of_mul_le_mul_left _ hl
    have ho : B*b ≤ L*R := h.oracle_sharp.1
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hB hbb).le,
      mul_le_mul_of_nonneg_left ho (show 0 ≤ D*a*T by positivity)]
  · dsimp only
    rw [div_pow,div_le_iff₀ hbb]
    have hz := h.pow_bound hu (2*m+1)
    push_cast at hz
    refine hz.trans (mul_le_mul ?_ (pow_le_pow_left₀ P.aff_pos.le
      (le_max_right _ _) _) (pow_nonneg P.aff_pos.le _) (exp_pos _).le)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hd'.le) (sq_nonneg _))

end
end RenewalQEC.Distance.Interval
