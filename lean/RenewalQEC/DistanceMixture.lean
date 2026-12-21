import RenewalQEC.DistanceGroups

/-! # F.1. Bayes risk of every nonnegative mixture of the two laws -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ}

def baseA (K : ℕ) : ℝ := K+1
def baseB (K m : ℕ) : ℝ := K-1+(2+Jrows m)*xB m
def switchB (m : ℕ) := (cB m-1)*xB m

theorem combo_limit (hk : 0 < K) (hm : 0 < m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun p => bayesRisk (combo K m a b p)) (𝓝[>] 0)
      (𝓝 (Nrows m * (a*baseA K + b*baseB K m + Jrows m*min a (b*switchB m)))) := by
  let W := combo K m a b
  let F (p : ℝ) (y : Row K m) := min (W p y false) (W p y true)
  have hbnd (p y) (l : Bool) : F p y = min (W p y l) (W p y (!l)) := by
    cases l <;> simp [F,min_comm]
  let f (u : Mask K) := a * frac 0 u ^ (m+1) + b * frac (3/4) u ^ (m+1)
  let s := min (a+b*xB m) (b*(cB m*xB m))
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hv : Tendsto (fun _ : ℝ => (3/4:ℝ)) (𝓝[>] 0) (𝓝 (3/4)) := tendsto_const_nhds
  have hsum : Tendsto (fun p => ∑ y, F p y) (𝓝[>] 0)
      (𝓝 (Nrows m * ((∑ u ∈ singles K, f u) + Jrows m * s))) := by
    apply sum_groups hk hm
    · intro R hR u hu
      have hr := (Finset.mem_powersetCard.mp hR).2
      have hA := two_limit hk hm hr hu hp zero_lt_one
        (by filter_upwards [self_mem_nhdsWithin] with p h; exact (show 0 < p from h).le)
      have hB := two_limit hk hm hr hu hv (by norm_num) (Eventually.of_forall fun _ => by norm_num)
      refine ((hA.1.const_mul a).add (hB.1.const_mul b)).congr' ?_
      filter_upwards [hA.2,hB.2] with p ha' hb'
      rw [hbnd _ _ (label (two R u)),min_eq_left
        (show W p (clean (two R u)) (label (two R u)) ≤ W p (clean (two R u)) (!label (two R u)) from add_le_add (mul_le_mul_of_nonneg_left ha' ha)
          (mul_le_mul_of_nonneg_left hb' hb))]
      rfl
    · intro y hy
      obtain ⟨⟨R,j,t⟩,hk',rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hr,hj,_⟩ := split_index.mp hk'
      obtain ⟨hu,hv',hw,hz⟩ := split_AB hk hm hr hj t
      have ht := ((hu.const_mul a).add (hw.const_mul b)).min
        ((hv'.const_mul a).add (hz.const_mul b))
      simp only [mul_one,mul_zero,zero_add,weightAt,Bool.false_xor,Bool.true_xor] at ht
      refine ht.congr' (Eventually.of_forall fun p => ?_)
      exact (hbnd p _ (label (splitAt K R j t))).symm
    · intro y hy hy'
      have hn : ∃ l, ¬lightAt y l := by
        by_contra! h
        exact (conflict_exhaustion hk hm (h false) (h true)).elim hy hy'
      obtain ⟨l,hl⟩ := hn
      have ht := ((negligible hl hp).const_mul a).add ((negligible hl hv).const_mul b)
      simp only [mul_zero,add_zero] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
      · filter_upwards [combo_nn K m ha hb] with p hh
        exact le_min (hh _ _) (hh _ _)
      · exact Eventually.of_forall fun p => (hbnd p y l).le.trans (min_le_left _ _)
  have hs : s = b*xB m + min a (b*switchB m) := by
    rw [add_min]
    unfold s switchB
    congr 1 <;> ring
  have hf : ∑ u ∈ singles K, f u = a*baseA K + b*((K:ℝ)-1+2*xB m) := by
    simp only [f,Finset.sum_add_distrib,← Finset.mul_sum,sum_frac hk,sub_zero,one_pow,
      show (1:ℝ)-3/4 = 1/4 by norm_num]
    unfold baseA xB
    ring
  rw [hf,hs] at hsum
  simp only [bayesRisk_bool]
  convert hsum using 2
  unfold baseB
  ring


end
end RenewalQEC.Distance
