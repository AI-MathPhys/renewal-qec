import RenewalQEC.DistanceDecision

/-! # F.3. Ideal affinity comparison and order of limits

The rate comparison separates the one-site algebra from the asymptotic
estimates on the two risk sequences. The index can be any sequence of
distances, in particular the odd ones.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

def idealBase (a b c p : ℝ) :=
  max (2*Real.sqrt (a*p)) (2*Real.sqrt b*(Real.sqrt a + Real.sqrt c))

/-- The squared affinity deficit is exactly a squared determinant. -/
theorem affinity_deficit {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    b*(Real.sqrt a + Real.sqrt c)^2 + (Real.sqrt a*Real.sqrt c - b)^2 =
      (a+b)*(b+c) := by
  calc
    _ = ((Real.sqrt a)^2+b)*(b+(Real.sqrt c)^2) := by ring
    _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hc]

theorem base_gap_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) :
    idealBase a b c (b+c) < 2*Real.sqrt ((a+b)*(b+c)) ↔ a*c ≠ b^2 := by
  have hi : 2*Real.sqrt (a*(b+c)) < 2*Real.sqrt ((a+b)*(b+c)) := by
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  rw [idealBase, max_lt_iff, and_iff_right hi, mul_assoc,
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), Real.lt_sqrt (by positivity),
    mul_pow, Real.sq_sqrt hb.le, ← affinity_deficit ha hc, lt_add_iff_pos_right,
    sq_pos_iff, sub_ne_zero, ← Real.sqrt_mul ha]
  exact not_congr ⟨fun h => by rw [← h, Real.sq_sqrt (mul_nonneg ha hc)],
    fun h => by rw [h, Real.sqrt_sq hb.le]⟩

/-- Exactly the conditionally independent endpoint law removes the strict gap. -/
theorem markov_exception {h p v : ℝ} (hp : 0 < p) (hh : p < h)
    (hv : 0 < v) (hv' : v < 1) :
    idealBase (h-p*(1-v)) (p*(1-v)) (p*v) p < 2*Real.sqrt (h*p) ↔ v ≠ p/(h+p) := by
  have hb := mul_pos hp (sub_pos.mpr hv')
  have ha : 0 ≤ h-p*(1-v) := by nlinarith
  have ht := base_gap_iff ha hb (mul_pos hp hv).le
  rw [show p*(1-v)+p*v = p by ring, sub_add_cancel] at ht
  rw [ht, ne_eq, ne_eq, eq_div_iff (by linarith : h+p ≠ 0)]
  apply not_congr
  rw [← sub_eq_zero, show (h-p*(1-v))*(p*v)-(p*(1-v))^2 = p*(v*(h+p)-p) by ring,
    mul_eq_zero, or_iff_right hp.ne', sub_eq_zero]

theorem lawB_base {h p : ℝ} (hp : 0 < p) (hh : p < h) :
    idealBase (h-p/4) (p/4) (3*p/4) p = 2*Real.sqrt ((h-p/4)*p) := by
  refine max_eq_left ?_
  have hl : Real.sqrt (3*p/4) ≤ Real.sqrt (h-p/4) := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_div hp.le, Real.sqrt_mul (show 0 ≤ h-p/4 by linarith)]
  rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg p)]

/-- Convert the two root limits into the exact B log-ratio exponent. -/
theorem lawB_log_ratio {h p : ℝ} (hp : 0 < p) (hh : p < h)
    {M O : ℕ → ℝ} {d : ℕ → ℕ} (pos : ∀ᶠ n in atTop, 0 < M n ∧ 0 < O n)
    (hm : Tendsto (fun n => (M n)^((d n : ℝ)⁻¹)) atTop (𝓝 (2*Real.sqrt (h*p))))
    (ho : Tendsto (fun n => (O n)^((d n : ℝ)⁻¹)) atTop
      (𝓝 (idealBase (h-p/4) (p/4) (3*p/4) p))) :
    Tendsto (fun n => Real.log (M n/O n)/(d n:ℝ)) atTop (𝓝 (Real.log (h/(h-p/4))/2)) := by
  have ha : 0 < h-p/4 := by linarith
  have hh' := hp.trans hh
  rw [lawB_base hp hh] at ho
  have ht := (hm.log (by positivity)).sub (ho.log (by positivity))
  have he : Real.log (2*Real.sqrt (h*p)) - Real.log (2*Real.sqrt ((h-p/4)*p)) =
      Real.log (h/(h-p/4))/2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_mul hh'.ne' hp.ne',
      Real.log_mul ha.ne' hp.ne', Real.log_div hh'.ne' ha.ne']
    ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [pos] with n hn
  rw [Real.log_rpow hn.1, Real.log_rpow hn.2, Real.log_div hn.1.ne' hn.2.ne']
  ring

/-- Distance after the low-rate limit. The exceptional d=3 term is immaterial. -/
theorem low_rate_then_distance {K : ℝ} (hk : 1 < K) :
    Tendsto (fun r : ℕ => (K-1+2*(1-(3/4:ℝ)^r))/(K-1+(2+2*r)*(1/4:ℝ)^r))
      atTop (𝓝 ((K+1)/(K-1))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have f := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hd := ((g.const_mul 2).add (f.const_mul 2)).const_add (K-1)
  have hn := ((h.const_sub 1).const_mul 2).const_add (K-1)
  have ht := hn.div hd (by linarith)
  convert ht using 1
  · ext r; simp only [Pi.div_apply, pow_one]; ring
  · congr 1; ring

end
end RenewalQEC.Distance
