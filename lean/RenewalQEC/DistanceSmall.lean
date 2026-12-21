import RenewalQEC.DistanceConflict
import RenewalQEC.DistanceSplitLimit

/-! # F.1. Negligible class masses outside the leading records -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ}

def scaled (K m : ℕ) (p v : ℝ) (y : Record K (2*m)) (b : Bool) :=
  experiment (source K p v) 0 (2*m) y b / p^(m+1)

def frac (v : ℝ) (u : Mask K) := single (1-v) 1 u

theorem single_scale (v p : ℝ) (u : Mask K) :
    single (p*(1-v)) p u = p * frac v u := by
  unfold frac single
  split_ifs <;> ring

theorem heavy_mass {x : Pattern K m} (hx : ¬light x)
    {v : ℝ → ℝ} {w : ℝ} (hv : Tendsto v (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun p => (∏ i, source K p (v p) (x i)) / p^(m+1)) (𝓝[>] 0) (𝓝 0) := by
  classical
  by_cases h : ∀ i, live (x i)
  · have hgt : m+1 < (active x).card := lt_of_not_ge fun e => hx ⟨h,e⟩
    let d (i : Places m) := if i ∈ active x then 1 else 0
    let g (p : ℝ) (i : Places m) := if (x i).2 then frac (v p) (x i).1 else
      if (x i).1 = flat K false then 1-K*p-p*(1-v p) else v p
    have hfac (i) (p : ℝ) : source K p (v p) (x i) = p^(d i) * g p i := by
      have hi := h i
      unfold g d
      simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
      generalize x i = z at hi ⊢
      rcases z with ⟨u,_|_⟩
      · simp [live] at hi
        by_cases he : u = flat K false
        · simp [source,renewal,site,he]
        have hne : flat K true ≠ flat K false := (hi.resolve_left he) ▸ he
        simp [source,renewal,site,hi.resolve_left he,hne]
      · simp [source,renewal,site,single_scale]
    have hd : ∑ i, d i = (active x).card := by simp [d]
    have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hg : ∀ i, ∃ a, Tendsto (fun p => g p i) (𝓝[>] 0) (𝓝 a) := by
      intro i
      unfold g frac single
      split_ifs <;> first | exact ⟨_,tendsto_const_nhds⟩ | exact ⟨_,hv⟩ |
        exact ⟨_,hv.const_sub 1⟩ | exact ⟨_,((hp.const_mul (K:ℝ)).const_sub 1).sub (hp.mul (hv.const_sub 1))⟩
    choose a ha using hg
    have ht := (hp.pow ((active x).card-(m+1))).mul (tendsto_finsetProd Finset.univ
      (fun i _ => ha i))
    rw [zero_pow (by omega : (active x).card-(m+1) ≠ 0),zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p h0
    have hp0 : 0 < p := h0
    simp only [hfac,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hd,
      pow_sub₀ _ hp0.ne' hgt.le]
    ring
  push Not at h
  obtain ⟨i,hi⟩ := h
  have h0 (p : ℝ) : source K p (v p) (x i) = 0 := by
    by_cases hb : (x i).2 = true
    · simp [live,hb,singles] at hi
      simp [source,renewal,site,hb,single,hi.1,hi.2.1,hi.2.2]
    simp [live,hb] at hi
    simp [source,renewal,site,hb,hi.1,hi.2]
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun p => ?_)
  have he : (∏ j, source K p (v p) (x j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (h0 p)
  simp [he]

theorem negligible {y : Record K (2*m)} {b : Bool} (hn : ¬lightAt y b)
    {v : ℝ → ℝ} {w : ℝ} (hv : Tendsto v (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun p => scaled K m p (v p) y b) (𝓝[>] 0) (𝓝 0) := by
  simp only [scaled,experiment,Finset.sum_div]
  have hh (x : Chain K (2*m)) : Tendsto
      (fun p => history (source K p (v p)) 0 y b x / p^(m+1)) (𝓝[>] 0) (𝓝 0) := by
    by_cases he : diff x = y.2
    · let z := unpack K (2*m) (terminalEquiv (2*m) (y.1,b),x)
      have hn' : ¬light z := by
        intro hz
        have ht : (fun i => (z i).2) = terminalEquiv (2*m) (y.1,b) := rfl
        apply hn
        refine ⟨z,?_,?_,hz⟩
        · unfold clean
          rw [ht,Equiv.symm_apply_apply]
          exact Prod.ext rfl he
        · rw [label,ht,Equiv.symm_apply_apply]
      simp only [history,noiseless,if_pos he,mul_one]
      exact heavy_mass hn' hv
    simp [history,noiseless,he]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => hh i)


end
end RenewalQEC.Distance
