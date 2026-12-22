import RenewalQEC.RateTilt
import RenewalQEC.IntervalTheorem

/-! # Explicit uniform constant for the critical Bayes decoder -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter
variable {K m : ℕ} {p v : ℝ}

def reserve (p w : ℝ) := √(p*w)*√(p*(1-w))
def rateFactor (K : ℕ) (p : ℝ) :=
  16*inner K p (cutoff K p)*prefactor K p / reserve p (cutoff K p)

theorem Model.reserve_pos (G : Model K p) : 0 < reserve p (cutoff K p) := by
  have hp := G.hp
  have hw := G.critical.1
  have hv := sub_pos.mpr G.critical.2
  unfold reserve
  positivity

theorem Model.factor_pos (G : Model K p) : 0 < rateFactor K p := by
  have hp := G.hp
  have ha := lt_trans (by positivity : 0 < 2*p) (G.quiet G.critical.1.le)
  have hc := G.coeff_pos
  have hs := G.slope_pos
  have hr := G.reserve_pos
  unfold rateFactor prefactor inner
  positivity

theorem atom_lower {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a ≤ c) :
    √a * √b ≤ c * (√b/√a) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,mul_self_sqrt ha.le]
  gcongr

theorem Model.design_gap (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ico (cutoff K p) 1) :
    let P := G.law hd (show v ∈ Set.Ioo (0:ℝ) 1 from ⟨G.critical.1.trans_le hv.1,hv.2⟩)
    let Q := G.law hd G.critical
    ((m:ℝ)+1)*(∑ z, ∑ t, P.balancedGap Q z t) ≤ rateFactor K p * bayesRisk P.tab := by
  let w := cutoff K p
  have hw := G.critical
  have hv' : v ∈ Set.Ioo (0:ℝ) 1 := ⟨hw.1.trans_le hv.1,hv.2⟩
  let P := G.law hd hv'
  let Q := G.law hd hw
  have hp := G.hp
  have hr := G.reserve_pos
  have ha : Q.a ≤ P.a := by
    change quietMass K p w ≤ quietMass K p v
    unfold quietMass w
    nlinarith [hv.1]
  have hc : Q.c ≤ P.c := mul_le_mul_of_nonneg_left hv.1 hp.le
  have hsep : 2*√Q.c ≤ √Q.a := by
    rw [le_sqrt (by positivity) Q.posA.le,mul_pow,sq_sqrt Q.hc.le]
    change 2^2*(p*w) ≤ quietMass K p w
    unfold quietMass w
    nlinarith [G.room,hw.1,hw.2]
  have hx : reserve p w ≤ P.a*(√Q.b/√Q.a) :=
    (mul_le_mul_of_nonneg_right (by linarith [sqrt_nonneg Q.c] : √Q.c ≤ √Q.a)
      (sqrt_nonneg Q.b)).trans (atom_lower Q.posA Q.hb ha)
  have hy : reserve p w ≤ P.c*(√Q.b/√Q.c) := atom_lower Q.hc Q.hb hc
  have hl := P.weighted_gap Q hr hx hy hsep
  have hm : P.tiltSum Q ≤ inner K p w :=
    (le_add_of_nonneg_right (mul_nonneg G.slope_pos.le (sub_nonneg.mpr hv.1))).trans_eq
      ((G.linear hd hv' hw).trans G.at_root.1)
  have hI : 0 ≤ inner K p w := by unfold inner; positivity
  have he : P.aff ≤ P.tiltSum Q := by
    rw [← sub_nonneg,P.single_gap Q]
    exact add_nonneg (gap_nn P.posA.le P.hb.le Q.posA Q.hb) (gap_nn P.hc.le P.hb.le Q.hc Q.hb)
  let D := (P.tiltSum Q)^(2*m+1)-P.aff^(2*m+1)
  have hD : 0 ≤ D := sub_nonneg.mpr (pow_le_pow_left₀ (by unfold Law.aff; positivity) he _)
  let s := √((m:ℝ)+1)
  have hs : s^2 = (m:ℝ)+1 := sq_sqrt (by positivity)
  have hu : 4*D*s ≤ prefactor K p * bayesRisk P.tab := G.power_relative hd hv
  change ((m:ℝ)+1)*(∑ z, ∑ t, P.balancedGap Q z t) ≤
    (16*inner K p w*prefactor K p / reserve p w)*bayesRisk P.tab
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,← hs]
  have hs0 : 0 ≤ s := sqrt_nonneg _
  calc
    _ = s*(reserve p w*s*(∑ z, ∑ t, P.balancedGap Q z t)) := by ring
    _ ≤ s*(64*P.tiltSum Q*D) := mul_le_mul_of_nonneg_left hl hs0
    _ ≤ s*(64*inner K p w*D) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hu hI]

theorem Model.rate_finite (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ico (cutoff K p) 1) :
    √((m:ℝ)+1)*excess p (design K m p (cutoff K p)) v ≤ 1+2*rateFactor K p := by
  have hv' : v ∈ Set.Ioo (0:ℝ) 1 := ⟨G.critical.1.trans_le hv.1,hv.2⟩
  let P := G.law hd hv'
  let Q := G.law hd G.critical
  let s := √((m:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  have hs1 : 1 ≤ s := by unfold s; exact one_le_sqrt.mpr (by simp)
  have hs2 : s^2 = (m:ℝ)+1 := sq_sqrt (by positivity)
  have hpos : 0 < bayesRisk P.tab := G.pos ⟨hv'.1.le,hv'.2⟩ m
  let B := ∑ z, ∑ t, P.balancedGap Q z t
  have hb : 0 ≤ B := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (balance_nn _ _) (P.edgeGap_nn Q z t)
  have hu : s^2*B ≤ rateFactor K p * bayesRisk P.tab := by rw [hs2]; exact G.design_gap hd hv
  have ht := P.balanced_transfer Q (inv_pos.mpr hs)
  rw [one_div, inv_inv] at ht
  change s*((risk P.tab (deterministicDecoder Q.opt) - bayesRisk P.tab)/bayesRisk P.tab) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  have hx : s*(1+s⁻¹) = s+1 := by field_simp
  have hy := mul_le_mul_of_nonneg_left ht hs.le
  rw [mul_sub,← mul_assoc,hx] at hy
  change s*risk P.tab (deterministicDecoder Q.opt) - (s+1)*bayesRisk P.tab ≤ s*((1+s)*B) at hy
  linarith only [hy,hu,mul_le_mul_of_nonneg_right hs1 (mul_nonneg hs.le hb)]

end
end RenewalQEC.Distance.Interval
