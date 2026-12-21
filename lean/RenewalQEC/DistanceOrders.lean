import RenewalQEC.DistanceCoincidence
import RenewalQEC.DistancePersistence

/-! # F.3. The exact fixed-distance coefficient and the two iterated limits -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


theorem fixed_tail (m : ℕ) {a : ℝ → ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun p => majSum m p (a p)/p^(m+1)) (𝓝[>] 0) (𝓝 (Nrows m)) := by
  have hh := (tail_equiv (fun _ => m) (p := fun p => p) tendsto_id ha).mul
    ((ha.pow m).const_mul (Nrows m))
  rw [one_pow,mul_one,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ha.eventually (lt_mem_nhds zero_lt_one)] with p hp ha'
  have h0 : 0 < p := hp
  have h1 : 0 < a p := ha'
  have hn := rows_pos m
  simp only [topTerm]
  field_simp

theorem fixed_minor (m : ℕ) (hm : 0 < m) :
    Tendsto (fun p : ℝ => minority m p (3*p/4)/p^(m+1)) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu := (hp.pow m).const_mul ((2:ℝ)^(2*m+1))
  rw [zero_pow hm.ne',mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp'
    have h0 : 0 < p := hp'
    exact div_nonneg (minority_bound m h0.le (by positivity : 0 ≤ 3*p/4) (by linarith)).1
      (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with p hp'
    have h0 : 0 < p := hp'
    rw [div_le_iff₀ (by positivity)]
    refine (minority_bound m h0.le (by positivity : 0 ≤ 3*p/4) (by linarith)).2.trans_eq ?_
    rw [mul_pow,mul_assoc,← pow_add,show m+(m+1) = 2*m+1 by omega]

def fixedRatio (K m : ℕ) := ((K:ℝ)-1+2*(1-(3/4)^(m+1))) / baseB K m

theorem fixed_markov (hk : 2 ≤ K) (hm : 0 < m) :
    Tendsto (fun p => matchedRisk K m p / p^(m+1)) (𝓝[>] 0)
      (𝓝 (Nrows m * ((K:ℝ)-1+2*(1-(3/4)^(m+1))))) := by
  obtain ⟨ha,hh⟩ := bases_one (p := fun p => p) K tendsto_id
  have he := ((fixed_tail m hh).sub (both_fixed hk m)).const_mul 2
  have hi := ((fixed_tail m ha).add (fixed_minor m hm)).const_mul ((K:ℝ)-1)
  have hu := he.add hi
  rw [show 2*(Nrows m-Nrows m*(3/4)^(m+1))+((K:ℝ)-1)*(Nrows m+0) =
    Nrows m * ((K:ℝ)-1+2*(1-(3/4)^(m+1))) by ring] at hu
  refine hu.congr' ?_
  filter_upwards [near_low hk] with p g
  rw [(g.identities m).1,commonPart]
  ring

theorem fixed_oracle (hk : 2 ≤ K) (hm : 0 < m) :
    Tendsto (fun p => trueOracle K m p / p^(m+1)) (𝓝[>] 0) (𝓝 (Nrows m*baseB K m)) := by
  refine (table_limits hk hm).2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hc : 0 ≤ p^(m+1) := pow_nonneg (le_of_lt (show 0 < p from hp)) _
  rw [trueOracle,oracle,bayesRisk_bool,bayesRisk_bool,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold tableB scaled
  rcases le_total (experiment (source K p (3/4)) 0 (2*m) y false)
    (experiment (source K p (3/4)) 0 (2*m) y true) with h|h
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hc)]

theorem fixed_ratio (hk : 2 ≤ K) (hm : 0 < m) :
    Tendsto (riskRatio K m) (𝓝[>] 0) (𝓝 (fixedRatio K m)) := by
  have hn := rows_pos m
  have hb := (coeff_pos hk m).2.2.2.1
  have hh := (fixed_markov hk hm).div (fixed_oracle hk hm) (mul_pos hn hb).ne'
  rw [mul_div_mul_left _ _ hn.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have h : 0 < p := hp
  simp only [riskRatio,Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity : p^(m+1) ≠ 0)]

theorem low_first (hk : 2 ≤ K) :
    Tendsto (fun m => limUnder (𝓝[>] (0:ℝ)) (riskRatio K m)) atTop
      (𝓝 (((K:ℝ)+1)/(K-1))) := by
  have hh := (low_rate_then_distance (K := (K:ℝ))
    (by exact_mod_cast (show 1 < K by omega))).comp (tendsto_add_atTop_nat 1)
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [(fixed_ratio hk (show 0 < m by omega)).limUnder_eq]
  simp [fixedRatio,baseB,Jrows,xB,show m ≠ 1 by omega]
  ring

theorem odd_distance_first (hk : 2 ≤ K) (hp : 0 < p) (hr : p < 1/((K:ℝ)+2)) :
    Tendsto (fun m => riskRatio K m p) atTop atTop :=
  (distance_first hk hp hr).comp (show Tendsto (fun m : ℕ => 2*m) atTop atTop from
    tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2*m) tendsto_id)

end
end RenewalQEC.Distance
