import RenewalQEC.DistancePlateau
import RenewalQEC.DistancePolicies

/-! # F.5 and A.7. The average-optimal rule is strictly suboptimal for minimax regret

Use the very same two physical renewal laws. The equal prior and a
nearby prior have equal leading surcharges, forcing the equal-prior
rule's regret under A to vanish at the leading scale.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau

variable {Y : Type} [Fintype Y]

def mixRule (U V : Y → Bool → ℝ) := deterministicDecoder (average U V)

theorem mix_control (U V : Y → Bool → ℝ) :
    reg U (mixRule U V) + reg V (mixRule U V) = surcharge U V 1 1 ∧
    reg U (mixRule U V) ≤ 2*(surcharge U V 1 1 - surcharge U V (1/2) 1) := by
  have h := mix_diff U V 1 1 (mixRule U V)
  simp only [mixRule,average,optimal_zero,one_mul] at h
  change reg U (mixRule U V) + reg V (mixRule U V) = _ at h
  have he : reg U (mixRule U V) + reg V (mixRule U V) = surcharge U V 1 1 := by
    simpa only [surcharge,one_mul] using h
  have hl : surcharge U V (1/2) 1 ≤ 1/2 * reg U (mixRule U V) + 1 * reg V (mixRule U V) := by
    rw [mix_diff,surcharge]
    exact sub_le_sub (bayesRisk_le_risk _ _) le_rfl
  exact ⟨he,by linarith only [he,hl]⟩

theorem scale_mix (U V : Y → Bool → ℝ) {r : ℝ} (hr : 0 < r) :
    let X := fun y l => U y l / r
    let Z := fun y l => V y l / r
    relative X Z (mixRule X Z) = relative U V (mixRule U V) := by
  intro X Z
  have hs : average X Z = average U V := by
    simp only [X,Z,div_eq_inv_mul]
    exact (rescale_policies U V (inv_pos.mpr hr)).2.2
  rw [mixRule,hs,mixRule,relative,relative]
  congr 1
  · rw [policy_loss U,bayesRisk_bool U]
    exact (risk_from_numerators U hr _).2.2
  · rw [policy_loss V,bayesRisk_bool V]
    exact (risk_from_numerators V hr _).2.2

def mixRisk (U V : Obs → Bool → ℝ) := relative U V (mixRule U V)

theorem average_limit {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun p => mixRisk (experiment (source 2 p p) (c*p) 2)
      (experiment (source 2 p (3/4)) (c*p) 2)) (𝓝[>] 0) (𝓝 (5/18)) := by
  let f := fun p => mixRule (A c p) (B c p)
  have h := charge hc zero_le_one zero_le_one
  have h' := charge hc (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
  norm_num at h h'
  have ht := (h.sub h').const_mul 2
  rw [sub_self,mul_zero] at ht
  have ha : Tendsto (fun p => reg (A c p) (f p)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun p => reg_nn _ _) (fun p => (mix_control _ _).2)
  have hb : Tendsto (fun p => reg (B c p) (f p)) (𝓝[>] 0) (𝓝 (15/8)) := by
    have hm := h.sub ha
    rw [sub_zero] at hm
    exact hm.congr fun p => by
      rw [← (mix_control _ _).1,add_sub_cancel_left]
  obtain ⟨hA,hB⟩ := individual hc
  have hu := (ha.div hA (by norm_num)).max (hb.div hB (by norm_num))
  norm_num at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact scale_mix _ _ (pow_pos (show 0 < p from hp) 2)

theorem average_strict {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), minimax (experiment (source 2 p p) (c*p) 2)
      (experiment (source 2 p (3/4)) (c*p) 2) < mixRisk (experiment (source 2 p p) (c*p) 2)
      (experiment (source 2 p (3/4)) (c*p) 2) :=
  (proportional_plateau hc).eventually_lt (average_limit hc) (by norm_num)

end Plateau
end
end RenewalQEC.Distance
