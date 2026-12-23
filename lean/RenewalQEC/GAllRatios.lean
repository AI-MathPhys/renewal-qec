import RenewalQEC.GPatchCorrection

/-! # C.1–2. Constants for the interior oracle branch and the tilt ratio. -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter
variable {K m : ℕ} {p v w : ℝ} {J : Set ℝ}

def tiltRatio (K : ℕ) (p v w : ℝ) :=
  (quietMass K p v*(√(p*(1-w))/√(quietMass K p w)) +
    p*(1-v)*(√(quietMass K p w)/√(p*(1-w))) +
    p*v*(√(p*(1-w))/√(p*w)) + p*(1-v)*(√(p*w)/√(p*(1-w)))) /
    max (inner K p v) (outer K p v)

theorem Model.uniform_interior (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    (p/4)*(inner K p v)^(2*m+1) ≤ √((2:ℝ)*m+1)*bayesRisk (table K m p v) := by
  let P := G.law hd hv
  have hp := G.hp
  have ha := P.posA
  have ha' : P.a ≤ 1 := by
    change quietMass K p v ≤ 1
    unfold quietMass
    exact sub_le_self _ (by have := hv.2; exact mul_nonneg hp.le (by linarith)) |>.trans
      (sub_le_self _ (by positivity))
  have hi : 2*√(p*P.a) ≤ 2 := by
    have h1 : p ≤ 1 := by linarith [P.ha]
    linarith [sqrt_le_one.mpr (mul_le_mul_of_nonneg_left ha' hp.le |>.trans
      (by simpa using h1))]
  have hs : √((m:ℝ)+1) ≤ √((2:ℝ)*m+1) :=
    sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hf := (oracle_scale hp ha m).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) (P.floor ha le_rfl)
    (top_pos m hp ha).le (by positivity))
  change p/4*(2*√(p*P.a))^(2*m+1) ≤ √((2:ℝ)*m+1)*bayesRisk P.tab
  rw [pow_succ]
  linarith only [hf,mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ p*(2*√(p*P.a))^(2*m))]

theorem Model.ratio_bounds (G : Model K p) (hc : IsCompact J)
    (hj : J ⊆ Set.Ioo (0:ℝ) 1) (hne : J.Nonempty) :
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧ ∀ v ∈ J, ∀ w ∈ J,
      e ≤ tiltRatio K p v w ∧ ∀ n : ℕ,
        tiltRatio K p v w ^ n ≤ exp (C*n*(v-w)^2) := by
  obtain ⟨e,he,he',hb⟩ := G.compact_box hc hj hne
  obtain ⟨m,hd⟩ := (distance_grows K).exists
  have hp := G.hp
  refine ⟨e/4,Box.scaleCost p e,by positivity,by unfold Box.scaleCost Box.quadCost; positivity,?_⟩
  intro v hv w hw
  let P := G.law hd (hj hv)
  let Q := G.law hd (hj hw)
  have h : Box e P := hb hd v hv
  have k : Box e Q := hb hd w hw
  have hu := h.gap_both k (t := v-w)
    (by simp only [P,Q,law,finiteLaw,quietMass]; ring)
    (by simp only [P,Q,law,finiteLaw]; ring)
    (by simp only [P,Q,law,finiteLaw]; ring)
  have hh : P.aff ≤ P.tiltSum Q := by
    rw [← sub_nonneg,P.single_gap Q]
    exact add_nonneg (gap_nn P.posA.le P.hb.le Q.posA Q.hb) (gap_nn P.hc.le P.hb.le Q.hc Q.hb)
  have hb' : P.base ≤ 4 := by
    refine max_le ?_ h.aff_hi
    have ha := h.bounds.1.2
    have h1 : p ≤ 1 := by linarith [P.ha]
    linarith [sqrt_le_one.mpr (mul_le_mul_of_nonneg_left ha hp.le |>.trans
      (by simpa using h1))]
  change e/4 ≤ P.tiltSum Q/P.base ∧ ∀ n : ℕ, (P.tiltSum Q/P.base)^n ≤ _
  constructor
  · rw [div_le_div_iff₀ (by norm_num) P.base_pos]
    linarith [mul_le_mul_of_nonneg_left hb' he.le,h.aff_lo]
  intro n
  rw [div_pow,div_le_iff₀ (pow_pos P.base_pos _)]
  exact (h.pow_bound hu n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ P.aff_pos.le (le_max_right _ _) _) (exp_pos _).le)

end
end RenewalQEC.Distance.Interval
