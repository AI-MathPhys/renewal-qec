import RenewalQEC.DistancePairRisk

/-! # Supplement A.6. Exact relative minimax limit for the single correlated pair -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace LinearPair


variable {K : ℕ}

variable {ι : Type} {l : Filter ι} {p v q : ι → ℝ} {w : ℝ}

theorem individual (hk : 0 < K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0)) :
    Tendsto (fun i => bayesRisk (lawA K (p i) (q i))) l (𝓝 (((K:ℝ)+1)/2)) ∧
    Tendsto (fun i => bayesRisk (lawB K (p i) (q i))) l (𝓝 ((K:ℝ)/2)) := by
  have h1 := mixture_risk hk hp hq zero_le_one le_rfl
  have h2 := mixture_risk hk hp hq le_rfl zero_le_one
  have he (p q : ℝ) : mix K 1 0 p q = lawA K p q := by funext y d; simp [mix,mixture]
  have hf (p q : ℝ) : mix K 0 1 p q = lawB K p q := by funext y d; simp [mix,mixture]
  norm_num [he,hf] at h1 h2
  exact ⟨h1,h2⟩

theorem charge (hk : 0 < K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun i => surcharge (lawA K (p i) (q i)) (lawB K (p i) (q i)) a b) l
      (𝓝 (min a (b*(1/2)))) := by
  obtain ⟨h1,h2⟩ := individual hk hp hq
  have ht := (mixture_risk hk hp hq ha hb).sub ((h1.const_mul a).add (h2.const_mul b))
  rw [add_sub_cancel_left] at ht
  exact ht

theorem bayes_limits (hk : 2 ≤ K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0)) :
    Tendsto (fun i => bayesRisk (table K (p i) (p i) (q i)) / p i) l (𝓝 (((K:ℝ)+1)/2)) ∧
    Tendsto (fun i => bayesRisk (table K (p i) (3/4) (q i)) / p i) l (𝓝 ((K:ℝ)/2)) := by
  have he (W : Rec K → Bool → ℝ) {s : ℝ} (hs : 0 < s) :
      bayesRisk (fun y b => W y b / s) = bayesRisk W / s := by
    rw [bayesRisk_bool,bayesRisk_bool,Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases le_total (W y false) (W y true) with h|h
    · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hs.le)]
    · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hs.le)]
  obtain ⟨ha,hb⟩ := individual (show 0 < K by omega) hp hq
  constructor
  · exact ha.congr' ((hp.eventually self_mem_nhdsWithin).mono fun _ h => he _ h)
  · exact hb.congr' ((hp.eventually self_mem_nhdsWithin).mono fun _ h => he _ h)

/-- No restriction on the ratio of the readout and data rates. -/
theorem pair_limit (hk : 2 ≤ K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0)) :
    Tendsto (fun i => minimax (table K (p i) (p i) (q i))
      (table K (p i) (3/4) (q i))) l (𝓝 (2/(3*(K:ℝ)+1))) := by
  have hk' : 0 < K := by omega
  obtain ⟨ha,hb⟩ := individual hk' hp hq
  have h1 := charge hk' hp hq (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
  have h2 := charge hk' hp hq zero_le_one zero_le_one
  have h3 := charge hk' hp hq (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 2)
  norm_num at h1 h2 h3
  have ht := dual_filter (fun i => lawA K (p i) (q i)) (fun i => lawB K (p i) (q i))
    (by positivity : (0:ℝ)<(K+1:ℝ)/2) (by positivity : (0:ℝ)<K/2)
    (by norm_num : (0:ℝ)<1/2) ha hb h1 (by norm_num; exact h2) h3
  rw [show (1:ℝ)/2/(1/2*((K+1:ℝ)/2)+(K:ℝ)/2) = 2/(3*(K:ℝ)+1) by field_simp; ring] at ht
  refine ht.congr' ?_
  filter_upwards [hp.eventually self_mem_nhdsWithin] with i hi
  exact scale_relative _ _ (show 0 < p i from hi)

end LinearPair

end
end RenewalQEC.Distance
