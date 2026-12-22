import RenewalQEC.GQuadratic

/-! # G.2. Stability of the full class MAP rule (G1)

The weighted gap bound avoids the exceptional set of histories. Consequently
there is no exponentially small additive remainder in this version. -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p e v w : ℝ}

namespace Box
variable {P Q : Law K m p}

def price (p e : ℝ) := 512*quadCost p e/(e^2*floorConst e)

theorem price_pos (hp : 0 < p) (he : 0 < e) (he' : e ≤ 1) : 0 < price p e := by
  have := floor_pos he he'
  unfold price quadCost
  positivity

theorem bill (h : Box e P) (k : Box e Q) {t : ℝ}
    (hu : P.tiltSum Q - P.aff ≤ 2*quadCost p e*t^2) :
    let d := (2:ℝ)*m+1
    (∑ z, ∑ j, P.balancedGap Q z j) ≤
      price p e * exp (scaleCost p e*d*t^2) * (d*t^2)*bayesRisk P.tab := by
  let a := P.tiltSum Q
  let b := P.aff
  let z := ∑ x, ∑ j, P.balancedGap Q x j
  let d := (2:ℝ)*m+1
  let L := √((m:ℝ)+1)
  let U := exp (scaleCost p e*d*t^2)
  have he := h.eps
  have hf := floor_pos he h.unit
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
  have ht := h.pow_bound hu (2*m+1)
  push_cast at ht
  have h1 : e^2*L*z ≤ 128*quadCost p e*(d*t^2)*U*b^(2*m+1) := by
    have h2 := mul_le_mul_of_nonneg_right hu hd
    have h3 := mul_le_mul h2 ht (pow_nonneg ha.le _) (by positivity)
    change e^2*L*z ≤ 64*a*(a^(2*m+1)-b^(2*m+1)) at hz
    change a*(a^(2*m+1)-b^(2*m+1)) ≤ (a-b)*d*a^(2*m+1) at hp
    change (a-b)*d*a^(2*m+1) ≤ 2*quadCost p e*t^2*d*(U*b^(2*m+1)) at h3
    linarith only [hz,hp,h3]
  have hor : 0 < bayesRisk P.tab := (top_pos m P.hp P.posA).trans_le (P.floor P.posA le_rfl)
  have hs : 2*√((2:ℝ)*m+2) ≤ 4*L := by
    unfold L
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
      mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb' : floorConst e*b^(2*m+1) ≤ 4*L*bayesRisk P.tab :=
    h.floor.trans (mul_le_mul_of_nonneg_right hs hor.le)
  change z ≤ 512*quadCost p e/(e^2*floorConst e)*U*(d*t^2)*bayesRisk P.tab
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hl
  have hU : 0 < U := exp_pos _
  linarith only [mul_le_mul_of_nonneg_left h1 hf.le,mul_le_mul_of_nonneg_left hb'
    (by positivity : 0 ≤ 128*quadCost p e*(d*t^2)*U)]

theorem optimize {x y B R C U : ℝ} (hx : 0 < x) (hr : 0 < R)
    (hc : 0 < C) (hu : 1 ≤ U) (h : B ≤ C*U*x^2*R)
    (ht : y-(1+x)*R ≤ (1+1/x)*B) :
    (y-R)/R ≤ (1+C)*U*(x+x^2) := by
  have hu' : 0 < U := by linarith
  have h1 := ht.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [show (1+1/x)*(C*U*x^2*R) = C*U*(x+x^2)*R by field_simp; ring] at h1
  rw [div_le_iff₀ hr]
  linarith only [h1,mul_le_mul_of_nonneg_right hu (mul_pos hx hr).le,
    mul_nonneg hu'.le (mul_nonneg (sq_nonneg x) hr.le)]

theorem decision (h : Box e P) (k : Box e Q) {t : ℝ} (ht : 0 < |t|)
    (hu : P.tiltSum Q - P.aff ≤ 2*quadCost p e*t^2) :
    let d := (2:ℝ)*m+1
    (risk P.tab (deterministicDecoder Q.opt)-bayesRisk P.tab)/bayesRisk P.tab ≤
      (1+price p e)*exp (scaleCost p e*d*t^2)*(√d*|t|+d*t^2) := by
  let d := (2:ℝ)*m+1
  have hd : 0 < d := by unfold d; positivity
  have he := h.eps
  have h1 : 1 ≤ exp (scaleCost p e*d*t^2) := one_le_exp_iff.mpr
    (by unfold scaleCost quadCost; positivity)
  have h2 : (√d*|t|)^2 = d*t^2 := by rw [mul_pow,sq_sqrt hd.le,sq_abs]
  have hr := (top_pos m P.hp P.posA).trans_le (P.floor P.posA le_rfl)
  have hx := mul_pos (sqrt_pos.mpr hd) ht
  dsimp only
  rw [← h2]
  exact optimize hx hr (price_pos P.hp he h.unit) h1 (by rw [h2]; exact h.bill k hu)
    (P.balanced_transfer Q hx)

end Box
end
end RenewalQEC.Distance
