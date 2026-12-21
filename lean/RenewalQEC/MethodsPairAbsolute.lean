import RenewalQEC.MethodsPairGlobal

/-! # A.6. Exact absolute minimax asymptote for any fixed K

Two Bayes decoders for differently weighted mixtures give the matching
upper bound. The example with square-root readout approaches the
coefficient strictly from below.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors


variable {Y : Type} [Fintype Y]

def absolute (A B : Y → Bool → ℝ) :=
  sInf (Set.range fun δ => max (reg A δ) (reg B δ))

theorem attained (A B : Y → Bool → ℝ) :
    ∃ δ, max (reg A δ) (reg B δ) = absolute A B ∧
      ∀ γ, absolute A B ≤ max (reg A γ) (reg B γ) := by
  obtain ⟨δ,h,h'⟩ := exists_min_over_randomizedDecoders
    (((continuous_risk_table A).sub (continuous_const (y := bayesRisk A))).max
      ((continuous_risk_table B).sub (continuous_const (y := bayesRisk B))))
  refine ⟨δ,h',?_⟩
  change max (reg A δ) (reg B δ) = absolute A B at h'
  rw [← h']
  exact h

def upper (h v w : ℝ) := max (4/3*(v-h)+2/3*w) (2/3*v+1/3*(w-h))

theorem sandwich (A B : Y → Bool → ℝ) :
    surcharge A B (1/2) 1 / (3/2) ≤ absolute A B ∧
    absolute A B ≤ upper (surcharge A B (1/2) 1) (surcharge A B 1 1)
      (surcharge A B (1/2) 2) := by
  obtain ⟨γ,hγ,hmin⟩ := attained A B
  have hl (δ : RandomizedDecoder Y Bool) : surcharge A B (1/2) 1 ≤ 1/2*reg A δ + 1*reg B δ := by
    rw [mix_diff,surcharge]
    exact sub_le_sub (bayesRisk_le_risk _ _) le_rfl
  constructor
  · rw [← hγ]
    linarith only [hl γ,le_max_left (reg A γ) (reg B γ),le_max_right (reg A γ) (reg B γ)]
  obtain ⟨δ,hd⟩ := exists_bayesOptimal_decoder (mixture A B 1 1)
  obtain ⟨ε,he⟩ := exists_bayesOptimal_decoder (mixture A B (1/2) 2)
  have hd' := mix_diff A B 1 1 δ
  have he' := mix_diff A B (1/2) 2 ε
  rw [hd,← surcharge] at hd'
  rw [he,← surcharge] at he'
  refine (hmin (blend δ ε (1/3) (by norm_num) (by norm_num))).trans ?_
  rw [blend_reg,blend_reg,upper]
  apply max_le_max
  · linarith only [hd',he',hl δ,reg_nn B ε]
  · linarith only [hd',he',hl ε,reg_nn A δ]

theorem scale_abs (A B : Y → Bool → ℝ) {p : ℝ} (hp : 0 < p) :
    absolute (fun y d => A y d / p) (fun y d => B y d / p) = absolute A B / p := by
  have h (W : Y → Bool → ℝ) (δ : RandomizedDecoder Y Bool) :
      reg (fun y d => W y d / p) δ = reg W δ / p := by
    rw [reg,reg,excessRisk_eq_sum,excessRisk_eq_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [LP.binary_loss,LP.binary_loss,LP.loss,LP.loss,max_div_div_right hp.le]
    ring
  obtain ⟨δ,hd,hmin⟩ := attained A B
  obtain ⟨ε,he,hmin'⟩ := attained (fun y d => A y d / p) (fun y d => B y d / p)
  apply le_antisymm
  · refine (hmin' δ).trans ?_
    rw [h,h,max_div_div_right hp.le,hd]
  · rw [← he,h,h,max_div_div_right hp.le]
    exact div_le_div_of_nonneg_right (hmin ε) hp.le

theorem absolute_limit {K : ℕ} (hk : 2 ≤ K) {ι : Type} {l : Filter ι} {p q : ι → ℝ}
    (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0)) :
    Tendsto (fun i => absolute (table K (p i) (p i) (q i)) (table K (p i) (3/4) (q i)) / p i)
      l (𝓝 (1/3)) := by
  have h : 0 < K := by omega
  have h1 := charge h hp hq (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
  have h2 := charge h hp hq zero_le_one zero_le_one
  have h3 := charge h hp hq (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 2)
  norm_num at h1 h2 h3
  have hl := h1.div_const (3/2)
  have hu := ((((h2.sub h1).const_mul (4/3)).add (h3.const_mul (2/3)))).max
    ((h2.const_mul (2/3)).add ((h3.sub h1).const_mul (1/3)))
  norm_num at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [hp.eventually self_mem_nhdsWithin] with i hi
    rw [← scale_abs _ _ (show 0 < p i from hi)]
  · exact (sandwich _ _).1
  · exact (sandwich _ _).2

theorem strict_minimax :
    ∀ᶠ u in 𝓝[>] (0 : ℝ),
      absolute (table 2 (u^2) (u^2) u) (table 2 (u^2) (3/4) u) < u^2/3 := by
  filter_upwards [below_global] with u hu
  obtain ⟨δ,hd⟩ := hu
  obtain ⟨_,_,hm⟩ := attained (table 2 (u^2) (u^2) u) (table 2 (u^2) (3/4) u)
  exact (hm δ).trans_lt hd

end PairFloors
end
end RenewalQEC.Methods
