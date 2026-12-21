import RenewalQEC.MethodsCodeRate

/-! # A.2. One common remainder bound for all randomized recovery rules -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Rate

open AuditF

variable {K : ℕ}

def signed (W : Table (Row K)) (y : Row K) := W y true - W y false

theorem split_limit (hk : 2 ≤ K) {v : ℝ → ℝ} {w : ℝ}
    (ht : Tendsto v (𝓝[>] 0) (𝓝 w)) (hv : ∀ᶠ p in 𝓝[>] (0:ℝ), v p ∈ Set.Icc (0:ℝ) 1)
    {y : Row K} (hy : y ∈ boundarySplitRecords K) :
    Tendsto (fun p => signed (rep3JointMass p (deadTimeRet K (v p))) y / p^2)
      (𝓝[>] 0) (𝓝 ((1-w)^2-2*w*(1-w))) := by
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hy
  let a := fun p => 1-((K:ℝ)+1)*p + p*v p
  let f := fun p => ((1-v p)^2 - 2*v p*(1-v p))*a p
  have hp : Tendsto (fun p => p) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    simpa [a] using (((hp.const_mul ((K:ℝ)+1)).const_sub 1).add (hp.mul ht))
  have hf : Tendsto f (𝓝[>] 0) (𝓝 ((1-w)^2-2*w*(1-w))) := by
    simpa [f] using ((((ht.const_sub 1).pow 2).sub ((ht.const_mul 2).mul (ht.const_sub 1))).mul ha)
  have he : Tendsto (fun p => tailBoundConst K * p) (𝓝[>] 0) (𝓝 0) := by
    simpa using hp.const_mul (tailBoundConst K)
  have hlo := hf.sub he
  have hhi := hf.add he
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hband : ∀ᶠ p in 𝓝[>] (0:ℝ),
      f p - tailBoundConst K*p ≤ signed (rep3JointMass p (deadTimeRet K (v p)))
        (splitRecord (K := K) i j) / p^2 ∧
      signed (rep3JointMass p (deadTimeRet K (v p))) (splitRecord (K := K) i j) / p^2 ≤
        f p + tailBoundConst K*p := by
    filter_upwards [hv,self_mem_nhdsWithin,(hp.const_mul ((K:ℝ)+1)).eventually_lt_const
      (by simp : ((K:ℝ)+1)*0 < 1)] with p h hp' hr
    change 0 < p at hp'
    obtain ⟨h₁,h₂,h₃,h₄⟩ := splitRecord_masses hk hp'.le hr.le h.1 h.2 (Finset.mem_filter.mp hij).2
    simp only at h₁ h₂ h₃ h₄
    rw [le_div_iff₀ (pow_pos hp' 2),div_le_iff₀ (pow_pos hp' 2)]
    unfold signed f a
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hband.mono fun _ h => h.1) (hband.mono fun _ h => h.2)

def unitGap (W : Table (Row K)) (b : Bool) (y : Row K) :=
  (W y (!b) - W y b) / bayesRisk W

theorem gaps (hk : 2 ≤ K) {y : Row K} (hy : y ∈ boundarySplitRecords K) :
    Tendsto (fun p => unitGap (horizonLawA K p) false y) (𝓝[>] 0)
      (𝓝 (2 / ((K:ℝ)+1) / 6)) ∧
    Tendsto (fun p => unitGap (horizonLawB K p) true y) (𝓝[>] 0)
      (𝓝 (5 / (8*(K:ℝ)-6) / 6)) := by
  have hh : (2:ℝ) ≤ K := by exact_mod_cast hk
  obtain ⟨ha,hb⟩ := horizon_bayesRisk_asymptotics hk
  have hp : Tendsto (fun p => p) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have e : ∀ᶠ p in 𝓝[>] (0:ℝ), p ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,hp.eventually_lt_const zero_lt_one] with p h h'
    exact ⟨(show 0 < p from h).le,h'.le⟩
  have h₁ := (split_limit hk hp e hy).div ha (by positivity)
  have h₂ := (split_limit hk (tendsto_const_nhds (x := (3:ℝ)/4))
    (Eventually.of_forall fun _ => by norm_num [Set.mem_Icc]) hy).neg.div hb (by linarith)
  rw [show ((1-(0:ℝ))^2-2*0*(1-0))/(3*K+3) = 2/(K+1)/6 by
    rw [div_div,div_eq_div_iff (by positivity) (by positivity)];ring] at h₁
  rw [show -((1-(3:ℝ)/4)^2-2*(3/4)*(1-3/4))/((12*K-9)/4) = 5/(8*K-6)/6 by
    have h : 0 < 8*(K:ℝ)-6 := by linarith
    have h' : 0 < 12*(K:ℝ)-9 := by linarith
    rw [div_div (5:ℝ),div_eq_div_iff (by positivity) (by positivity)];ring] at h₂
  constructor
  · refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p h
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 (show 0 < p from h).ne') _ _
  · refine h₂.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p h
    simp only [Pi.div_apply]
    rw [← neg_div,div_div_div_cancel_right₀ (pow_ne_zero 2 (show 0 < p from h).ne'),
      signed,neg_sub]
    rfl

end Rate
end
end RenewalQEC.Methods
