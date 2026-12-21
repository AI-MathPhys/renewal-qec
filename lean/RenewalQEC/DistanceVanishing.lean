import RenewalQEC.DistanceExactRisks
import RenewalQEC.DistanceSlopes

/-! # F.3. Simultaneous limits of the error terms after normalization -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


theorem tail_equiv {ι : Type} {l : Filter ι} (d : ι → ℕ) {p a : ι → ℝ}
    (hp : Tendsto p l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 1)) :
    Tendsto (fun i => majSum (d i) (p i) (a i) / topTerm (d i) (p i) (a i)) l (𝓝 1) := by
  have hp0 := hp.mono_right nhdsWithin_le_nhds
  have he := ((hp0.div ha one_ne_zero).const_sub 1).inv₀ (by norm_num)
  norm_num at he
  have hh : ∀ᶠ i in l, 0 < p i ∧ p i < a i :=
    (hp.eventually self_mem_nhdsWithin).and (hp0.eventually_lt ha zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [hh] with i hi
    exact (one_le_div (top_pos _ hi.1 (hi.1.trans hi.2))).mpr
      (top_le_maj _ hi.1.le (hi.1.trans hi.2).le)
  · filter_upwards [hh] with i hi
    rw [div_le_iff₀ (top_pos _ hi.1 (hi.1.trans hi.2)),mul_comm,← div_eq_mul_inv]
    exact maj_le_top _ hi.1.le hi.2

theorem bases_one {ι : Type} {l : Filter ι} (K : ℕ) {p : ι → ℝ}
    (hp : Tendsto p l (𝓝[>] 0)) :
    Tendsto (fun i => 1-K*p i-p i/4) l (𝓝 1) ∧ Tendsto (fun i => 1-K*p i) l (𝓝 1) := by
  have h0 := hp.mono_right nhdsWithin_le_nhds
  have hh := (h0.const_mul (K:ℝ)).const_sub 1
  constructor
  · simpa using hh.sub (h0.div_const 4)
  · simpa using hh

theorem normalized_zero {f g w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    (hs : ∀ᶠ m in atTop, 0 < g m ∧ 0 ≤ f m ∧ f m ≤ w m * g m) :
    Tendsto (fun m => f m / g m) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_
  · exact hs.mono fun _ h => div_nonneg h.2.1 h.1.le
  · exact hs.mono fun _ h => (div_le_iff₀ h.1).mpr h.2.2

section
variable {p : ℕ → ℝ} (hk : 2 ≤ K) (hp : Tendsto p atTop (𝓝[>] 0))
include hk hp

theorem simultaneous_small :
    Tendsto (fun m => bothLoss m (1-K*p m) (p m) / topTerm m (p m) (1-K*p m)) atTop (𝓝 0) := by
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 15/16)
    (by norm_num)).const_mul 2
  rw [mul_zero] at he
  refine normalized_zero he ?_
  filter_upwards [hp.eventually (near_low hk)] with m g
  exact ⟨top_pos _ g.hp g.positive.2,both_small m g.hp (by linarith [g.space.1,g.hp])⟩

theorem minority_negligible :
    Tendsto (fun m => minority m (p m) (3*p m/4) / topTerm m (p m) (1-K*p m-p m/4))
      atTop (𝓝 0) := by
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).const_mul 2
  rw [mul_zero] at he
  refine normalized_zero he ?_
  filter_upwards [hp.eventually (near_low hk)] with m g
  have hm := minority_bound m g.hp.le (by linarith [g.hp] : 0 ≤ 3*p m/4) (by linarith [g.hp])
  exact ⟨top_pos _ g.hp g.positive.1,hm.1,hm.2.trans (minority_small m g.hp
    (by linarith [g.space.1,g.hp]))⟩

theorem oracle_remainder :
    Tendsto (fun m => residual K m (p m) / topTerm m (p m) (1-K*p m-p m/4)) atTop (𝓝 0) ∧
    Tendsto (fun m => residual K m (p m) / topTerm m (p m) (1-K*p m)) atTop (𝓝 0) := by
  constructor <;> refine normalized_zero oracleCost_zero ?_
  · filter_upwards [hp.eventually (near_low hk)] with m g
    exact ⟨top_pos _ g.hp g.positive.1,(g.identities m).2⟩
  · filter_upwards [hp.eventually (near_low hk)] with m g
    have he := (g.identities m).2
    refine ⟨top_pos _ g.hp g.positive.2,he.1,he.2.trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g.positive.1.le (by linarith [g.hp]) _)
        (mul_nonneg (rows_pos _).le (pow_nonneg g.hp.le _))
    · unfold oracleCost envelope; positivity

theorem oracle_joint :
    Tendsto (fun m => trueOracle K m (p m) / topTerm m (p m) (1-K*p m-p m/4))
      atTop (𝓝 ((K:ℝ)-1)) := by
  have h := ((tail_equiv (fun m => m) hp (bases_one K hp).1).add
    (minority_negligible hk hp)).const_mul ((K:ℝ)-1)
  have hg := (oracle_remainder hk hp).1.add h
  rw [add_zero,mul_one,zero_add] at hg
  exact hg.congr (fun m => by simp only [residual,commonPart]; ring)

theorem excess_joint :
    Tendsto (fun m => (matchedRisk K m (p m) - trueOracle K m (p m)) /
      topTerm m (p m) (1-K*p m)) atTop (𝓝 2) := by
  have h := (((tail_equiv (fun m => m) hp (bases_one K hp).2).sub
    (simultaneous_small hk hp)).const_mul 2).sub (oracle_remainder hk hp).2
  simp only [sub_zero,mul_one] at h
  refine h.congr' ?_
  filter_upwards [hp.eventually (near_low hk)] with m g
  rw [(g.identities m).1]
  unfold residual; ring

end

end
end RenewalQEC.Distance
