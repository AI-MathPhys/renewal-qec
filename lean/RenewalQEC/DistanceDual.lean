import RenewalQEC.DistanceMixture

/-! # F.1. Bounding minimax relative regret by three ordinary Bayes problems

Use mixture weights (2s,1), (s,1), (s,2). The middle mixture gives a
lower bound for all rules. Randomization between optimizers of the other
two mixtures attains the limiting lower bound when all three excesses
have the same leading order.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {Y : Type} [Fintype Y]

def surcharge (A B : Y → Bool → ℝ) (a b : ℝ) :=
  bayesRisk (mixture A B a b) - (a*bayesRisk A + b*bayesRisk B)

def reg (A : Y → Bool → ℝ) (δ : RandomizedDecoder Y Bool) := risk A δ - bayesRisk A

theorem reg_nn (A : Y → Bool → ℝ) (δ : RandomizedDecoder Y Bool) :
    0 ≤ reg A δ := sub_nonneg.mpr (bayesRisk_le_risk _ _)

theorem mix_diff (A B : Y → Bool → ℝ) (a b : ℝ) (δ : RandomizedDecoder Y Bool) :
    a*reg A δ + b*reg B δ = risk (mixture A B a b) δ - (a*bayesRisk A+b*bayesRisk B) := by
  have h : risk (mixture A B a b) δ = a*risk A δ+b*risk B δ := by
    simp only [risk,mixture,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  rw [h,reg,reg]; ring

theorem dual_lower (A B : Y → Bool → ℝ) {s : ℝ} (hs : 0 < s)
    (hA : 0 < bayesRisk A) (hB : 0 < bayesRisk B) :
    surcharge A B s 1 / (s*bayesRisk A + bayesRisk B) ≤ minimax A B := by
  obtain ⟨δ,hδ⟩ := minimax_attained A B
  rw [← hδ,div_le_iff₀ (by positivity)]
  have ha : reg A δ ≤ relative A B δ * bayesRisk A := (div_le_iff₀ hA).mp (le_max_left _ _)
  have hb : reg B δ ≤ relative A B δ * bayesRisk B := (div_le_iff₀ hB).mp (le_max_right _ _)
  calc
    _ ≤ s*reg A δ+1*reg B δ := by
      rw [mix_diff,surcharge]; exact sub_le_sub (bayesRisk_le_risk _ _) le_rfl
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ha hs.le]

def blend (δ ε : RandomizedDecoder Y Bool) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    RandomizedDecoder Y Bool where
  prob y l := (1-t)*δ.prob y l + t*ε.prob y l
  nonneg y l := add_nonneg (mul_nonneg (by linarith) (δ.nonneg y l))
    (mul_nonneg ht (ε.nonneg y l))
  sum_one y := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    δ.sum_one,ε.sum_one]; ring

theorem blend_reg (A : Y → Bool → ℝ) (δ ε : RandomizedDecoder Y Bool)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    reg A (blend δ ε t ht ht') = (1-t)*reg A δ + t*reg A ε := by
  have h : risk A (blend δ ε t ht ht') = (1-t)*risk A δ+t*risk A ε := by
    unfold risk
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => by
      simp only [blend]; ring
  rw [reg,h,reg,reg]; ring

def upperMix (s t a b h u v : ℝ) :=
  max (((1-t)*(u-h)+t*v)/(s*a)) (((1-t)*u+t*(v-h))/b)

theorem dual_upper (A B : Y → Bool → ℝ) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hA : 0 < bayesRisk A) (hB : 0 < bayesRisk B) :
    minimax A B ≤ upperMix s t (bayesRisk A) (bayesRisk B) (surcharge A B s 1)
      (surcharge A B (2*s) 1) (surcharge A B s 2) := by
  obtain ⟨δ,hd⟩ := exists_bayesOptimal_decoder (mixture A B (2*s) 1)
  obtain ⟨ε,he⟩ := exists_bayesOptimal_decoder (mixture A B s 2)
  have hd' := mix_diff A B (2*s) 1 δ
  have he' := mix_diff A B s 2 ε
  rw [hd,← surcharge] at hd'
  rw [he,← surcharge] at he'
  have h (γ : RandomizedDecoder Y Bool) : surcharge A B s 1 ≤ s*reg A γ + 1*reg B γ := by
    rw [mix_diff,surcharge]; exact sub_le_sub (bayesRisk_le_risk _ _) le_rfl
  refine (minimax_le A B (blend δ ε t ht ht') hA.le).2.trans ?_
  change max (reg A _ / _) (reg B _ / _) ≤ _
  rw [blend_reg,blend_reg,upperMix]
  apply max_le_max
  · have h1 : s*reg A δ ≤ surcharge A B (2*s) 1-surcharge A B s 1 := by linarith [h δ]
    have h2 : s*reg A ε ≤ surcharge A B s 2 := by linarith [reg_nn B ε]
    rw [← div_div,div_le_div_iff_of_pos_right hA,le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left h2 ht]
  · have h1 : reg B δ ≤ surcharge A B (2*s) 1 := by nlinarith [mul_nonneg hs.le (reg_nn A δ)]
    have h2 : reg B ε ≤ surcharge A B s 2-surcharge A B s 1 := by linarith [h ε]
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left h2 ht)) hB.le


end
end RenewalQEC.Distance
