import RenewalQEC.DistanceEndpointLoss

/-! # F.3. Relative bounds valid at arbitrarily small positive rates -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


variable {a h : ℝ}

theorem tail_twice (m : ℕ) (hp : 0 < p) (ha : 2*p ≤ a) :
    majSum m p a ≤ 2*topTerm m p a := by
  have h : p < a := by linarith
  have h0 := hp.trans h
  have hx : 1/2 ≤ 1 - p/a := by
    have := (div_le_iff₀ h0).mpr (by linarith : p ≤ 1/2*a)
    linarith
  refine (maj_le_top m hp.le h).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-p/a)]
  nlinarith [top_pos m hp h0]

theorem minority_small (m : ℕ) (hp : 0 < p) (ha : 16*p ≤ a) :
    (2*p)^(2*m+1) ≤ 2*(1/4)^m * topTerm m p a := by
  have h0 : 0 < a := by linarith
  have hn : 1 ≤ Nrows m := by
    unfold Nrows
    exact_mod_cast (Nat.choose_pos (by omega : m+1 ≤ 2*m+1))
  calc
    _ = 2*p*(4*p^2)^m := by rw [pow_add,pow_mul,show (2*p)^2 = 4*p^2 by ring]; ring
    _ ≤ 2*p*(1/4*p*a)^m := by
      gcongr 2*p*?_^m
      nlinarith [mul_le_mul_of_nonneg_left ha hp.le]
    _ = 2*(1/4)^m * (1*p^(m+1)*a^m) := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := by unfold topTerm; gcongr

theorem both_small (m : ℕ) (hp : 0 < p) (hh : 16*p ≤ h) :
    0 ≤ bothLoss m h p ∧ bothLoss m h p ≤ 2*(15/16)^m * topTerm m p h := by
  have h0 : 0 < h := by linarith
  have hs := both_chernoff m hp (by linarith : p < h)
  refine ⟨hs.1,le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ)<2^(m+1))⟩
  have hn := rows_pos m
  refine hs.2.trans ((tail_twice m (by positivity : 0 < 7*p/4)
    (by linarith : 2*(7*p/4) ≤ h+p/4)).trans ?_)
  calc
    _ = 2*Nrows m*(7*p/4)*(7*p/4*(h+p/4))^m := by unfold topTerm; rw [mul_pow]; ring
    _ ≤ 2*Nrows m*(2*p)*(15/16*2*p*h)^m := by
      gcongr 2*Nrows m*?_*?_^m
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left hh hp.le]
    _ = _ := by unfold topTerm; simp only [mul_pow,pow_succ]; ring

def oracleCost (m : ℕ) := 4*(1/4:ℝ)^(m+1) + envelope m (3/4)

theorem oracleCost_zero : Tendsto oracleCost atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have e := envelope_zero (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  simpa only [oracleCost,pow_succ,mul_zero,zero_mul,add_zero] using (((h.mul_const (1/4)).const_mul 4).add e :
    Tendsto (fun m => 4*((1/4:ℝ)^m*(1/4)) + envelope m (3/4)) _ _)


namespace Law
variable (P : Law K m p)

theorem self_rho (ha : 16*p ≤ P.a) (hb : P.b = p/4) :
    P.rho P/(2*Real.sqrt (p*P.a)) ≤ 3/4 := by
  have hp := P.hp
  have hv := mul_pos hp P.posA
  have hs := Real.sqrt_pos.mpr hv
  have he := Real.sq_sqrt hv.le
  have hu : P.u P ≤ p := by
    unfold u
    rw [mul_comm P.c P.b,hb]
    have h : Real.sqrt (p/4*P.c) ≤ p/2 := Real.sqrt_le_iff.mpr
      ⟨by positivity,by nlinarith [mul_lt_mul_of_pos_left P.hc' hp]⟩
    linarith
  have hr : Real.sqrt (P.b*P.a) ≤ Real.sqrt (p*P.a)/2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by rw [hb]; nlinarith⟩
  have ht : p ≤ Real.sqrt (p*P.a)/4 := by nlinarith [mul_le_mul_of_nonneg_left ha hp.le]
  rw [div_le_iff₀ (by positivity),rho,mul_comm P.a P.b]
  linarith

theorem boundary_small (ha : 16*p ≤ P.a) (hb : P.b = p/4) (hc : P.b + P.c = p) :
    0 ≤ P.boundaryLoss P.opt ∧ P.boundaryLoss P.opt ≤ oracleCost m * topTerm m p P.a := by
  have hp := P.hp
  have ht := top_pos m hp P.posA
  have hf : P.fee P ≤ envelope m (3/4) * topTerm m p P.a := by
    rw [← div_le_iff₀ ht]
    exact (normalized_fee m hp P.posA (P.rho_nn P) (P.u_le P hc hc)).trans
      (envelope_mono m (div_nonneg (P.rho_nn P) (by positivity)) (P.self_rho ha hb))
  refine ⟨Finset.sum_nonneg fun _ _ => P.loss_nn _ _,P.boundary_oracle.trans ?_⟩
  rw [oracleCost,add_mul]
  refine add_le_add ?_ hf
  refine (mul_le_mul_of_nonneg_left (tail_twice m P.hb (by linarith : 2*P.b ≤ P.a))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold topTerm
  rw [hb,show p/4 = (1:ℝ)/4*p by ring,mul_pow]
  ring

end Law

end
end RenewalQEC.Distance
