import RenewalQEC.IntervalMargins

/-! # Uniform change of the binomial group mass under local alternatives -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real
variable {q r u s B p v w : ℝ} {k j K : ℕ}

theorem mass_pos (hq : q ∈ Set.Ioo (0:ℝ) 1) (k j : ℕ) : 0 < mass q k j :=
  mul_pos (pow_pos hq.1 _) (pow_pos (sub_pos.mpr hq.2) _)

theorem change_mass (hq : q ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hs : 0 < s) (hn : (k:ℝ)+j = s^2) (ht : |center q k j| ≤ s)
    (hb : 0 < B) (hd : |r-q| *s ≤ B) (h : B ≤ s*(q*(1-q))/2) :
    exp (-(B+B^2)/(q*(1-q)/2)^2)*mass q k j ≤ mass r k j := by
  have hq1 := hq.1
  have hq2 := sub_pos.mpr hq.2
  have hr1 := hr.1
  have hr2 := sub_pos.mpr hr.2
  have hd' : |r-q| ≤ q*(1-q)/2 := by
    apply le_of_mul_le_mul_right _ hs
    linarith
  have h1 := abs_le.mp hd'
  have hm : (q*(1-q)/2)^2 ≤ r*(1-r) := by
    rw [sq]
    exact mul_le_mul (by nlinarith [h1.1]) (by nlinarith [h1.2]) (by positivity) hr1.le
  have hu : ((k:ℝ)*(1-q/r)+(j:ℝ)*(1-(1-q)/(1-r)))*(r*(1-r)) =
      (r-q)*center q k j - ((r-q)*s)^2 := by
    unfold center
    field_simp
    linear_combination -(r-q)^2*hn
  have h2 : |(r-q)*center q k j| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans hd
  have h3 : ((r-q)*s)^2 ≤ B^2 := by
    rw [← sq_abs,abs_mul,abs_of_pos hs]
    exact pow_le_pow_left₀ (by positivity) hd 2
  have h4 : -(B+B^2)/(r*(1-r)) ≤ (k:ℝ)*(1-q/r)+(j:ℝ)*(1-(1-q)/(1-r)) :=
    (div_le_iff₀ (by positivity)).mpr (by rw [hu]; linarith [(abs_le.mp h2).1])
  have h5 : -(B+B^2)/(q*(1-q)/2)^2 ≤ -(B+B^2)/(r*(1-r)) := by
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm
  rw [← log_le_log_iff (mul_pos (exp_pos _) (mass_pos hq k j)) (mass_pos hr k j),
    log_mul (exp_pos _).ne' (mass_pos hq _ _).ne',log_exp,mass,mass,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1-x/y ≤ log y-log x := by
    have hh := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at hh
    linarith
  linarith only [h5,h4,mul_le_mul_of_nonneg_left (aux hq1 hr1) (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left (aux hq2 hr2) (Nat.cast_nonneg j)]

def group (K : ℕ) (p v : ℝ) := ratio (quietMass K p v) (p*v)

theorem Model.group_range (G : Model K p) (hv : 0 < v) :
    group K p v ∈ Set.Ioo (0:ℝ) 1 :=
  ratio_range (lt_trans (mul_pos (by norm_num) G.hp) (G.quiet hv.le)) (mul_pos G.hp hv)

theorem Model.group_large (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    3/4 < group K p v := by
  have hp := G.hp
  have hh : 16*p ≤ quietMass K p v := by unfold quietMass; nlinarith [G.room,hv.1]
  have ha : 0 < quietMass K p v := by linarith
  have hc := mul_pos hp hv.1
  rw [group,ratio,lt_div_iff₀ (by positivity)]
  have h : 3*√(p*v) < √(quietMass K p v) := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
      mul_pow,sq_sqrt hc.le,sq_sqrt ha.le]
    nlinarith [hv.2]
  linarith

theorem root_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |√y-√x| *√x ≤ |y-x| := by
  have he : y-x = (√y-√x)*(√y+√x) := by nlinarith [sq_sqrt hx.le,sq_sqrt hy.le]
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < √y+√x)]
  exact mul_le_mul_of_nonneg_left (by simp) (abs_nonneg _)

/-- A Lipschitz bound relative to the center v. No derivative at zero is used. -/
theorem Model.group_change (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    |group K p w-group K p v| ≤ 2*|w-v|/v := by
  let a := √(quietMass K p v)
  let b := √(p*v)
  let c := √(quietMass K p w)
  let d := √(p*w)
  have hp := G.hp
  have hvp := hv.1
  have ha := lt_trans (mul_pos (by norm_num) G.hp) (G.quiet hv.1.le)
  have hc := lt_trans (mul_pos (by norm_num) G.hp) (G.quiet hw.1.le)
  have hb := mul_pos hp hv.1
  have hd := mul_pos hp hw.1
  have ha' : 0 < a := sqrt_pos.mpr ha
  have hb' : 0 < b := sqrt_pos.mpr hb
  have hc' : 0 < c := sqrt_pos.mpr hc
  have hd' : 0 < d := sqrt_pos.mpr hd
  have h1 : b ≤ a := sqrt_le_sqrt (by nlinarith [G.quiet hv.1.le,hv.2])
  have h2 : b ≤ c := sqrt_le_sqrt (by nlinarith [G.quiet hw.1.le,hv.2])
  have hr : |c-a| *b ≤ p*|w-v| := by
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg (c-a))).trans ((root_diff ha hc).trans_eq ?_)
    rw [show quietMass K p w - quietMass K p v = p*(w-v) by unfold quietMass; ring,
      abs_mul,abs_of_pos hp]
  have ht : |b-d| *b ≤ p*|w-v| := by
    rw [abs_sub_comm]
    refine (root_diff hb hd).trans_eq ?_
    rw [← mul_sub,abs_mul,abs_of_pos hp]
  have hl : |c/(c+d)-a/(a+b)| *b^2 ≤ 2*p*|w-v| := by
    rw [div_sub_div _ _ (by positivity) (by positivity),abs_div,abs_of_pos (by positivity :
      0 < (c+d)*(a+b)),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [show c*(a+b)-(c+d)*a=(c-a)*b+(b-d)*a by ring]
    have he := abs_add_le ((c-a)*b) ((b-d)*a)
    rw [abs_mul,abs_mul,abs_of_pos hb',abs_of_pos ha'] at he
    have hu : (|c-a| *b+|b-d| *a)*b ≤ (a+b)*(p*|w-v|) := by
      linarith [mul_le_mul_of_nonneg_left hr hb'.le,mul_le_mul_of_nonneg_left ht ha'.le]
    have hm := mul_le_mul_of_nonneg_left (by linarith : b ≤ 2*(c+d))
      (by positivity : 0 ≤ (a+b)*(p*|w-v|))
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg b),
      mul_le_mul_of_nonneg_right hu hb'.le,hm]
  rw [show b^2 = p*v from sq_sqrt hb.le] at hl
  rw [le_div_iff₀ hvp]
  change |c/(c+d)-a/(a+b)| *v ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith

end
end RenewalQEC.Distance.Interval
