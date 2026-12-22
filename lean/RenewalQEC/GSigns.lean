import RenewalQEC.GSurface

/-! # G.5. Exact perturbative constants and conditional sign transfer

No floating-point result is an axiom. The three line enclosures, the
analytical transfer bounds and continuity are explicit hypotheses. -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real

def bridge (q : ℝ) := 4*q*(1-q)
def pathRatio (u : ℝ) := 12*u/0.15
def kappa (u v q : ℝ) :=
  15*u/bridge q + (2*v/0.15 + 256*(pathRatio u)^2/(1-pathRatio u))/(bridge q)^2

def perturb (q : ℝ) := kappa (1/10^8) (1/10^10) q

theorem scale_checks :
    (1/10^8:ℝ)^2 = 1/10^16 ∧ (1/10^10:ℝ)^2 = 1/10^20 ∧
    pathRatio (1/10^8) < 1 ∧ 1 < pathRatio (√0.005) ∧
    0.15 < 2*√(0.91*0.0075) ∧ perturb 0.001 < 0.00014 ∧ perturb 0.008 < 0.000007 := by
  have h : 0.07 < √0.005 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have h' : 0.075 < √(0.91*0.0075) := (lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_num,by norm_num,by norm_num [pathRatio],?_,?_,?_,?_⟩
  · unfold pathRatio; rw [lt_div_iff₀ (by norm_num)]; linarith
  · linarith
  · norm_num [perturb,kappa,pathRatio,bridge]
  · norm_num [perturb,kappa,pathRatio,bridge]

theorem upper_transfer {B x k y : ℝ} (hB : 0 ≤ B)
    (hx : B ≤ exp k*x) (hy : x < y*(1-k)) (hk : k < 1) : B < y := by
  have hu : 1-k ≤ exp (-k) := by linarith [add_one_le_exp (-k)]
  have h1 := mul_le_mul_of_nonneg_left hu hB
  have h2 := mul_le_mul_of_nonneg_right hx (exp_pos (-k)).le
  rw [mul_comm (exp k),mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at h2
  exact lt_of_mul_lt_mul_right ((h1.trans h2).trans_lt hy) (by linarith : 0 ≤ 1-k)

theorem lower_transfer {B x k y : ℝ} (hx : 0 ≤ x)
    (hl : exp (-k)*x ≤ B) (hy : y < (1-k)*x) : y < B :=
  hy.trans_le ((mul_le_mul_of_nonneg_right (show 1-k ≤ exp (-k) by
    linarith [add_one_le_exp (-k)]) hx).trans hl)

theorem signs {a b c x y z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : a ≤ exp (perturb 0.001)*x) (hl : exp (-perturb 0.008)*y ≤ b)
    (hv : c ≤ exp (perturb 0.008)*z)
    (hx : x < 0.99917) (hy : 1.00028 < y) (hz : z < 0.988) :
    a < 0.99931 ∧ 1.00027 < b ∧ c < 0.98801 := by
  have h1 : perturb 0.001 < 0.00014 := scale_checks.2.2.2.2.2.1
  have h2 : perturb 0.008 < 0.000007 := scale_checks.2.2.2.2.2.2
  refine ⟨upper_transfer ha hu ?_ (by linarith),lower_transfer (by linarith : 0 ≤ y) hl ?_,
    upper_transfer hc hv ?_ (by linarith)⟩
  · refine hx.trans_le ?_
    norm_num [perturb,kappa,pathRatio,bridge]
  · exact lt_of_lt_of_le (by norm_num : (1.00027:ℝ) < (1-0.000007)*1.00028)
      (mul_le_mul (by linarith) hy.le (by norm_num) (by linarith))
  · linarith

theorem crossings (B : ℝ → ℝ → ℝ)
    (hq : ContinuousOn (B 0.30) (Set.Icc 0.001 0.008))
    (hw : ContinuousOn (fun w => B w 0.008) (Set.Icc 0.30 0.75))
    (h : B 0.30 0.001 < 0.99931 ∧ 1.00027 < B 0.30 0.008 ∧ B 0.75 0.008 < 0.98801) :
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, B 0.30 q = 1) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, B w 0.008 = 1) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨q,hq',eq⟩ := intermediate_value_Icc (by norm_num : (0.001:ℝ) ≤ 0.008) hq
    (show (1:ℝ) ∈ Set.Icc (B 0.30 0.001) (B 0.30 0.008) by constructor <;> linarith)
  obtain ⟨w,hw',ew⟩ := intermediate_value_Icc' (by norm_num : (0.30:ℝ) ≤ 0.75) hw
    (show (1:ℝ) ∈ Set.Icc (B 0.75 0.008) (B 0.30 0.008) by constructor <;> linarith)
  change B w 0.008 = 1 at ew
  exact ⟨⟨q,⟨lt_of_le_of_ne hq'.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hq'.2 (by rintro rfl; linarith)⟩,eq⟩,
    ⟨w,⟨lt_of_le_of_ne hw'.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hw'.2 (by rintro rfl; linarith)⟩,ew⟩⟩

end
end RenewalQEC.Distance.Surface
