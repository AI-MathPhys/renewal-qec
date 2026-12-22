import RenewalQEC.IntervalRoot

/-! # Linear slack and quadratic mismatch at the critical design -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real

variable {K m : ℕ} {p v w : ℝ}

def slope (K : ℕ) (p w : ℝ) :=
  p * ((√(p*w)/√(p*(1-w)) - √(p*(1-w))/√(quietMass K p w)) +
       (√(quietMass K p w)/√(p*(1-w)) - √(p*(1-w))/√(p*w)))

def quad (p a b : ℝ) := (p*(a+b))^2/(a*b*(√a*√b))
def coeff (K : ℕ) (p w : ℝ) :=
  quad p (quietMass K p w) (p*(1-w)) + quad p (p*w) (p*(1-w))

theorem Model.slope_pos (G : Model K p) : 0 < slope K p (cutoff K p) := by
  have hp := G.hp
  have hv := G.critical.1
  have ht := sub_pos.mpr G.critical.2
  have ha := lt_trans (by positivity : 0 < 2*p) (G.quiet hv.le)
  have hd := G.at_root.2
  unfold slope
  apply mul_pos hp
  apply add_pos <;> apply sub_pos.mpr <;> rw [div_lt_div_iff₀ (by positivity) (by positivity),
    mul_self_sqrt (by positivity)] <;> first | exact hd | rw [mul_comm (√(p*_))]; exact hd

theorem Model.coeff_pos (G : Model K p) : 0 < coeff K p (cutoff K p) := by
  have hp := G.hp
  have hv := G.critical.1
  have ht := sub_pos.mpr G.critical.2
  have ha := lt_trans (by positivity : 0 < 2*p) (G.quiet hv.le)
  unfold coeff quad
  positivity

theorem quad_bound {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 ≤ t)
    (ht' : p*t < b) :
    gap (a+p*t) (b-p*t) a b ≤ quad p a b * t^2 := by
  have hx := mul_nonneg hp.le ht
  have h1 : 0 ≤ (a+p*t)*b := by positivity
  have h2 : 0 ≤ (b-p*t)*a := mul_nonneg (sub_nonneg.mpr ht'.le) ha.le
  let u := √((a+p*t)*b)
  let r := √((b-p*t)*a)
  have he : (u-r)*(u+r) = p*t*(a+b) := by
    rw [mul_comm (u-r),← sq_sub_sq]
    unfold u r
    rw [sq_sqrt h1,sq_sqrt h2]
    ring
  have hl : a*b ≤ (u+r)^2 := by
    have hu : u^2 = (a+p*t)*b := sq_sqrt h1
    nlinarith [mul_nonneg (show 0 ≤ u from sqrt_nonneg _) (show 0 ≤ r from sqrt_nonneg _)]
  have h3 := mul_le_mul_of_nonneg_left hl (sq_nonneg (u-r))
  rw [← mul_pow,he] at h3
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √a*√b)
  rw [gap_id (by positivity) (sub_nonneg.mpr ht'.le) ha hb,quad]
  change (u-r)^2 ≤ _
  field_simp
  linarith

def Model.law (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1)) (hv : v ∈ Set.Ioo (0:ℝ) 1) :=
  finiteLaw G.hk hd G.hp hv.1 hv.2 (G.quiet hv.1.le)

theorem Model.linear (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    (G.law hd hv).tiltSum (G.law hd hw) + slope K p w*(v-w) = outer K p w := by
  let Q := G.law hd hw
  have he : Q.tiltSum Q = Q.aff := by
    have hh := Q.single_gap Q
    have hz {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : gap a b a b = 0 := by
      apply (mul_left_inj' (by positivity : √a * √b ≠ 0)).mp
      rw [gap_id ha.le hb.le ha hb,mul_comm b a,sub_self]
      ring
    rw [hz Q.posA Q.hb,hz Q.hc Q.hb] at hh
    linarith
  change _ = Q.aff
  rw [← he]
  simp only [Q,Law.tiltSum,law,finiteLaw,slope,quietMass]
  ring

theorem Model.quadratic (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) (h : w ≤ v) :
    let P := G.law hd hv
    let Q := G.law hd hw
    P.tiltSum Q - P.aff ≤ coeff K p w * (v-w)^2 := by
  let P := G.law hd hv
  let Q := G.law hd hw
  have ha : P.a = Q.a+p*(v-w) := by simp only [P,Q,law,finiteLaw,quietMass]; ring
  have hc : P.c = Q.c+p*(v-w) := by simp only [P,Q,law,finiteLaw]; ring
  have hb : P.b = Q.b-p*(v-w) := by simp only [P,Q,law,finiteLaw]; ring
  have ht : p*(v-w) < Q.b := by linarith [P.hb]
  change P.tiltSum Q - P.aff ≤ (quad p Q.a Q.b + quad p Q.c Q.b) * _
  rw [P.single_gap Q,ha,hb,hc,add_mul]
  exact add_le_add (quad_bound Q.posA Q.hb G.hp (sub_nonneg.mpr h) ht)
    (quad_bound Q.hc Q.hb G.hp (sub_nonneg.mpr h) ht)

end
end RenewalQEC.Distance.Interval
