import RenewalQEC.GLocalizedBill

/-! # C.2. The exact multiplicative stability estimate of Lemma S5. -/
namespace RenewalQEC.Distance.Box
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p e : ℝ} {P Q : Law K m p}

def localPrice (p e : ℝ) := 256*quadCost p e/e^2

theorem scaled_bill (h : Box e P) (k : Box e Q) {t : ℝ}
    (hu : P.tiltSum Q - P.aff ≤ 2*quadCost p e*t^2) :
    let d := (2:ℝ)*m+1
    √(d+1)*(∑ z, ∑ j, P.balancedGap Q z j) ≤
      localPrice p e * (d*t^2)*(P.tiltSum Q)^(2*m+1) := by
  let a := P.tiltSum Q
  let b := P.aff
  let z := ∑ x, ∑ j, P.balancedGap Q x j
  let d := (2:ℝ)*m+1
  let L := √((m:ℝ)+1)
  have he := h.eps
  have hb : 0 < b := P.aff_pos
  have ha : 0 < a := P.tilt_pos Q
  have hd : 0 ≤ d := by unfold d; positivity
  have hl : 0 < L := by unfold L; positivity
  have hc : 0 ≤ quadCost p e := by unfold quadCost; positivity
  have hh : b ≤ a := by
    rw [← sub_nonneg,P.single_gap Q]
    exact add_nonneg (gap_nn P.posA.le P.hb.le Q.posA Q.hb) (gap_nn P.hc.le P.hb.le Q.hc Q.hb)
  have hz := P.weighted_gap Q (pow_pos he 2) (h.reserve k).1 (h.reserve k).2 k.sep
  have hp := gap_power ha hb hh (2*m)
  push_cast at hp
  have h1 : e^2*L*z ≤ 128*quadCost p e*(d*t^2)*a^(2*m+1) := by
    have h2 := mul_le_mul_of_nonneg_right hu hd
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg ha.le (2*m+1))
    change e^2*L*z ≤ 64*a*(a^(2*m+1)-b^(2*m+1)) at hz
    change a*(a^(2*m+1)-b^(2*m+1)) ≤ (a-b)*d*a^(2*m+1) at hp
    change (a-b)*d*a^(2*m+1) ≤ 2*quadCost p e*t^2*d*a^(2*m+1) at h3
    linarith only [hz,hp,h3]
  have hs : 2*√((2:ℝ)*m+2) ≤ 4*L := by
    unfold L
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
      mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnn : 0 ≤ z := sum_nonneg fun x _ => sum_nonneg fun j _ =>
    mul_nonneg (balance_nn _ _) (P.edgeGap_nn Q x j)
  change √(d+1)*z ≤ 256*quadCost p e/e^2*(d*t^2)*a^(2*m+1)
  rw [show d+1 = (2:ℝ)*m+2 by unfold d; ring,div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h1,mul_le_mul_of_nonneg_right hs (mul_nonneg hnn (sq_nonneg e))]

theorem scaled_excess (h : Box e P) (k : Box e Q) {t : ℝ} (ht : 0 < |t|)
    (hu : P.tiltSum Q - P.aff ≤ 2*quadCost p e*t^2) :
    let d := (2:ℝ)*m+1
    √((2:ℝ)*m+2)*(risk P.tab (deterministicDecoder Q.opt)-bayesRisk P.tab) ≤
      (32+localPrice p e)*(√d*|t|+d*t^2)*(P.tiltSum Q)^(2*m+1) := by
  let d := (2:ℝ)*m+1
  let x := √d*|t|
  let L := √((2:ℝ)*m+2)
  let A := (P.tiltSum Q)^(2*m+1)
  have hd : 0 < d := by unfold d; positivity
  have hx : 0 < x := mul_pos (sqrt_pos.mpr hd) ht
  have hl : 0 < L := by unfold L; positivity
  have ha : 0 < A := pow_pos (P.tilt_pos Q) _
  have hh : P.aff ≤ P.tiltSum Q := by
    rw [← sub_nonneg,P.single_gap Q]
    exact add_nonneg (gap_nn P.posA.le P.hb.le Q.posA Q.hb) (gap_nn P.hc.le P.hb.le Q.hc Q.hb)
  have hf : L*P.boundaryLoss P.opt ≤ 32*A := P.boundary_cap.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.aff_pos.le hh _) (by norm_num))
  have hx' : x^2 = d*t^2 := by unfold x; rw [mul_pow,sq_sqrt hd.le,sq_abs]
  have hz := h.scaled_bill k hu
  dsimp only at hz ⊢
  rw [show (2:ℝ)*m+1+1 = 2*m+2 by ring,← hx'] at hz
  rw [← hx']
  have hz' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1+1/x)
  change (1+1/x)*(L*_) ≤ (1+1/x)*(localPrice p e*x^2*A) at hz'
  rw [show (1+1/x)*(localPrice p e*x^2*A) = localPrice p e*(x+x^2)*A by
    field_simp; ring] at hz'
  refine (mul_le_mul_of_nonneg_left (P.localized_transfer Q hx) hl.le).trans ?_
  change L*_ ≤ (32+localPrice p e)*(x+x^2)*A
  linarith only [hz',mul_le_mul_of_nonneg_left hf hx.le,mul_nonneg (sq_nonneg x) ha.le]

end
end RenewalQEC.Distance.Box
