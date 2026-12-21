import RenewalQEC.MethodsFinite
import RenewalQEC.DistancePlateau
import RenewalQEC.HorizonNonIdentifiability

/-! # A.2 and F.1. Linear remainders at each fixed finite distance

The constants can depend on distance, horizon and (for the plateau)
the proportionality constant. No joint uniformity is used here.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Rate

open Distance AuditF

variable {K m : ℕ} {v : ℝ → ℝ}

theorem point (z : Site K) (hv : MeromorphicAt v 0) :
    MeromorphicAt (fun p => source K p (v p) z) 0 := by
  unfold source renewal site single
  split_ifs <;> fun_prop

theorem experiment_regular (K n : ℕ) (c : ℝ) (hv : MeromorphicAt v 0) :
    Regular (fun p => experiment (source K p (v p)) (c*p) n) := by
  intro y b
  apply of_meromorphic
  apply MeromorphicAt.fun_sum
  intro z _
  unfold history
  apply MeromorphicAt.mul
  · apply MeromorphicAt.fun_prod
    intro i _
    exact point _ hv
  · apply MeromorphicAt.fun_prod
    intro j _
    apply MeromorphicAt.fun_prod
    intro i _
    split_ifs <;> fun_prop

def pen (K m : ℕ) (c p : ℝ) :=
  minimax (experiment (source K p p) (c*p) (2*m))
    (experiment (source K p (3/4)) (c*p) (2*m))

theorem penalty_germ (hk : 2 ≤ K) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) : Germ (pen K m c) := by
  apply minimax_germ (experiment_regular K (2*m) c (MeromorphicAt.id 0))
    (experiment_regular K (2*m) c (.const (3/4) _))
  have ht : Tendsto (fun p => c*p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)).const_mul c
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const zero_lt_one,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : 0 < 1/((K:ℝ)+1)))]
    with p hp hq hr
  change 0 < p at hp
  have hq' : c*p ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hc hp.le,hq.le⟩
  obtain ⟨h1,hh,_⟩ := source_regime hk hp hr
  have hp1 : p < 1 := by linarith
  have aux (w : ℝ) (hw : 0 < w) (hu : w < 1) : 0 < oracle (source K p w) (c*p) (2*m) := by
    obtain ⟨h,_,i,hi⟩ := H_max hk hp hr hw hu
    rw [← hi] at h
    exact oracle_positive (renew_nn hp hh hw hu) h hq' _
  exact ⟨aux _ hp hp1,aux _ (by norm_num) (by norm_num)⟩

theorem ideal_linear (hk : 2 ≤ K) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      |idealPenalty K m p - (if m = 1 then 10/(21*(K:ℝ)-7) else penalty K (m+1))| ≤ C*p := by
  have he : idealPenalty K m = pen K m 0 := by funext p; simp [idealPenalty,pen]
  exact Germ.linear (he.symm ▸ penalty_germ hk m le_rfl) (S9 hk hm)

theorem plateau_linear {c : ℝ} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), |pen 2 1 c p - 10/71| ≤ C*p :=
  (penalty_germ (by decide) 1 (zero_le_one.trans hc)).linear (Plateau.proportional_plateau hc)

abbrev Row (K : ℕ) := Fin (K+1) → Fin 2 → Bool

theorem horizon_regular (hk : 2 ≤ K) (hv : MeromorphicAt v 0) :
    Regular (fun p => (rep3JointMass (T := K+1) p (deadTimeRet K (v p)))) := by
  intro y b
  apply of_meromorphic
  apply MeromorphicAt.fun_sum
  intro z _
  apply MeromorphicAt.fun_prod
  intro i _
  simp_rw [wordProb_deadTime_succ hk _ _ (deadTimeRet_zero _) (deadTimeRet_K K _)]
  split_ifs <;> fun_prop

theorem horizon_pos (hk : 2 ≤ K) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < bayesRisk (horizonLawA K p) ∧ 0 < bayesRisk (horizonLawB K p) := by
  have hh : (2:ℝ) ≤ K := by exact_mod_cast hk
  obtain ⟨ha,hb⟩ := horizon_bayesRisk_asymptotics hk
  filter_upwards [ha.eventually_const_lt (by positivity : (0:ℝ) < 3*K+3),
    hb.eventually_const_lt (by linarith : (0:ℝ) < (12*K-9)/4)] with p h₁ h₂
  have hn {a : ℝ} (ha : 0 < a / p^2) : 0 < a :=
    lt_of_not_ge fun h => ha.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  exact ⟨hn h₁,hn h₂⟩

theorem horizon_linear (hk : 2 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      |horizonMinimaxRelRisk K p - 10 / (21*(K:ℝ)-7)| ≤ C*p := by
  have ha : Regular (horizonLawA K) := horizon_regular hk (.id 0)
  have hb : Regular (horizonLawB K) := horizon_regular hk (.const _ _)
  exact (minimax_germ ha hb (horizon_pos hk)).linear (horizon_k_minimax_relative_risk hk)

end Rate
end
end RenewalQEC.Methods
