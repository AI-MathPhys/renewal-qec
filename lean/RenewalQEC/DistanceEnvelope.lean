import RenewalQEC.DistanceInterior
import RenewalQEC.DistanceMarked

/-! # F.2. Relative minimax bound at finite distance -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


def envelope (m : ℕ) (x : ℝ) := (2*(m:ℝ)+1) * (2*(m:ℝ)+2) * x^(2*m)

theorem envelope_zero {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Tendsto (fun m => envelope m x) atTop (𝓝 0) := by
  have hz : x^2 < 1 := by nlinarith
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (sq_nonneg x) hz
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (sq_nonneg x) hz
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x) hz
  convert ((h2.const_mul 4).add (h1.const_mul 6)).add (h0.const_mul 2) using 1
  · ext m
    simp only [envelope,pow_mul]
    ring
  · norm_num

theorem envelope_mono {x y : ℝ} (m : ℕ) (hx : 0 ≤ x) (h : x ≤ y) :
    envelope m x ≤ envelope m y :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) (by positivity)

theorem normalized_fee (m : ℕ) {a u w : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hw : 0 ≤ w) (hu : u ≤ p) :
    2*(2*(m:ℝ)+1)*u*w^(2*m) / topTerm m p a ≤ envelope m (w/(2*Real.sqrt (p*a))) := by
  have h := mul_pos hp ha
  have hs := Real.sqrt_pos.mpr h
  have hg : (2*Real.sqrt (p*a))^(2*m) = (2:ℝ)^(2*m)*(p*a)^m := by
    rw [mul_pow,pow_mul (Real.sqrt _),Real.sq_sqrt h.le]
  rw [envelope,div_pow,← mul_div_assoc,div_le_div_iff₀ (top_pos _ hp ha) (by positivity),hg]
  calc
    _ ≤ 2*(2*(m:ℝ)+1)*p*w^(2*m)*(2^(2*m)*(p*a)^m) := by gcongr
    _ = (2*(m:ℝ)+1)*w^(2*m)*p^(m+1)*a^m*2^(2*m+1) := by rw [mul_pow]; ring
    _ ≤ (2*(m:ℝ)+1)*w^(2*m)*p^(m+1)*a^m*((2*(m:ℝ)+2)*Nrows m) :=
      mul_le_mul_of_nonneg_left (central_lower m) (by positivity)
    _ = _ := by unfold topTerm; ring

namespace Law
variable (P Q : Law K m p)

theorem rho_nn : 0 ≤ P.rho Q := by unfold rho u; positivity
theorem fee_nn : 0 ≤ P.fee Q := by unfold fee rho u; positivity

theorem u_le (hp : P.b + P.c = p) (hq : Q.b + Q.c = p) : P.u Q ≤ p := by
  have h1 := P.hb
  have h2 := Q.hb
  have h3 := P.hc
  have h4 := Q.hc
  unfold u
  rw [Real.sqrt_mul h3.le,Real.sqrt_mul h1.le]
  nlinarith [sq_nonneg (Real.sqrt P.c - Real.sqrt Q.b),
    sq_nonneg (Real.sqrt P.b - Real.sqrt Q.c),
    Real.sq_sqrt h1.le,Real.sq_sqrt h2.le,Real.sq_sqrt h3.le,Real.sq_sqrt h4.le]

theorem uniform_ideal {a : ℝ} (ha : 0 < a) (hp : a ≤ P.a) (hq : a ≤ Q.a)
    (hP : P.b + P.c = p) (hQ : Q.b + Q.c = p) :
    0 ≤ minimax P.tab Q.tab ∧ minimax P.tab Q.tab ≤ P.fee Q / topTerm m p a ∧
    P.fee Q / topTerm m p a ≤ envelope m (P.rho Q/(2*Real.sqrt (p*a))) := by
  have ht := top_pos m P.hp ha
  have h1 := P.floor ha hp
  have h2 := Q.floor ha hq
  have hs := minimax_le P.tab Q.tab (deterministicDecoder (P.common Q)) (ht.le.trans h1)
  refine ⟨hs.1,hs.2.trans ?_,normalized_fee m P.hp ha (P.rho_nn Q) (P.u_le Q hP hQ)⟩
  apply max_le
  · exact (div_le_div_of_nonneg_right (P.common_excess Q (P.common_tracks Q).1)
      (ht.le.trans h1)).trans (div_le_div_of_nonneg_left (P.fee_nn Q) ht h1)
  · rw [P.fee_symm Q]
    exact (div_le_div_of_nonneg_right (Q.common_excess P (P.common_tracks Q).2)
      (ht.le.trans h2)).trans (div_le_div_of_nonneg_left (Q.fee_nn P) ht h2)

end Law

end
end RenewalQEC.Distance
