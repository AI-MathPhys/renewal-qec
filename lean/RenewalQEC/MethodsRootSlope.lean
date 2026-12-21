import RenewalQEC.NoisySyndromeCSS
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # A.4. Simplicity and displacement of the subcritical noisy root -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Readout

variable {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

variable {κ x : ℝ}

theorem scaled_derivative (hk : 0 ≤ κ) (hx : x < 1) :
    ∃ d : ℝ, (cssMult C P C.zeroClass : ℝ) + cssMult C P C.barLClass ≤ d ∧
      HasDerivAt (noisyScaledMargin C P K κ) d x := by
  let D := fun a : ℕ => (a : ℝ) * (1 - x) ^ (a - 1) / ((1 - x) ^ a) ^ 2
  have h1 := sub_pos.mpr hx
  have hd (a : ℕ) : HasDerivAt (fun v : ℝ => ((1 - v) ^ a)⁻¹) (D a) x := by
    have he := (((hasDerivAt_id' x).const_sub 1).fun_pow a).inv (pow_ne_zero _ h1.ne')
    simpa [D, Pi.inv_def] using he
  have ht : HasDerivAt
      (fun v : ℝ => ∑ Z ∈ weightMMinChains C P K, ((1 - v) ^ (C.halfDist - bdCount Z))⁻¹)
      (∑ Z ∈ weightMMinChains C P K, D (C.halfDist - bdCount Z)) x :=
    HasDerivAt.fun_sum (A := fun Z v => ((1 - v) ^ (C.halfDist - bdCount Z))⁻¹)
      fun Z _ => hd _
  let N := (cssMult C P C.zeroClass : ℝ) + cssMult C P C.barLClass
  have hl : HasDerivAt (fun v => N * v - (cssMult C P C.zeroClass : ℝ)) N x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul N).sub_const
      (cssMult C P C.zeroClass : ℝ))
  refine ⟨_,?_,hl.add (ht.const_mul κ)⟩
  exact le_add_of_nonneg_right (mul_nonneg hk (Finset.sum_nonneg fun _ _ => by
    unfold D
    positivity))

theorem simple (hK : 2 ≤ K) (hk : 0 ≤ κ) (hx : x < 1)
    (hr : noisyLimitingMargin C P K κ x = 0) :
    ∃ d > 0, HasDerivAt (noisyLimitingMargin C P K κ) d x := by
  have h1 := pow_pos (sub_pos.mpr hx) C.halfDist
  rw [noisyLimitingMargin_eq_mul_scaled C P hK κ hx] at hr
  have he := (mul_eq_zero.mp hr).resolve_left h1.ne'
  obtain ⟨d,hd,hd'⟩ := scaled_derivative (K := K) C P hk hx
  have hN : (0 : ℝ) < cssMult C P C.zeroClass := by exact_mod_cast cssMult_zero_pos C P
  have hp := (add_pos_of_pos_of_nonneg hN (Nat.cast_nonneg _)).trans_le hd
  have h := (((hasDerivAt_id' x).const_sub 1).fun_pow C.halfDist).mul hd'
  rw [he, mul_zero, zero_add] at h
  refine ⟨_,mul_pos h1 hp,h.congr_of_eventuallyEq ?_⟩
  exact (gt_mem_nhds hx).mono fun _ hy => noisyLimitingMargin_eq_mul_scaled C P hK κ hy

theorem signs (hK : 2 ≤ K) (hk : 0 ≤ κ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hr : noisyLimitingMargin C P K κ x = 0) {v : ℝ} (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    (v < x → noisyLimitingMargin C P K κ v < 0) ∧
    (x < v → 0 < noisyLimitingMargin C P K κ v) := by
  rw [noisyLimitingMargin_eq_mul_scaled C P hK κ hx.2] at hr
  have he := (mul_eq_zero.mp hr).resolve_left (pow_pos (sub_pos.mpr hx.2) _).ne'
  have hm := noisyScaledMargin_strictMono (K := K) C P hk
  have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le,hx.2⟩
  rw [noisyLimitingMargin_eq_mul_scaled C P hK κ hv.2]
  have h1 := pow_pos (sub_pos.mpr hv.2) C.halfDist
  exact ⟨fun h => mul_neg_of_pos_of_neg h1 ((hm hv hx' h).trans_eq he),
    fun h => mul_pos h1 (he.symm.trans_lt (hm hx' hv h))⟩

theorem displacement (hK : 2 ≤ K) (hk : 0 ≤ κ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hr : noisyLimitingMargin C P K κ x = 0) :
    x ≤ cssLimitingThreshold C P ∧ (κ = 0 → x = cssLimitingThreshold C P) ∧
      (0 < κ → x < cssLimitingThreshold C P) := by
  have ht := cssLimitingThreshold_mem_Ioo C P
  have hq := (mul_pos (Q_ro_zero_pos C P hK)
    (pow_pos (sub_pos.mpr ht.2) _)).trans_le (Q_ro_ge_Q_ro_zero_mul C P hK ht.1.le ht.2.le)
  have he : noisyLimitingMargin C P K κ (cssLimitingThreshold C P) =
      κ * Q_ro C P K (cssLimitingThreshold C P) := by
    have hN : (0 : ℝ) < cssMult C P C.zeroClass := by exact_mod_cast cssMult_zero_pos C P
    have hsum := add_pos_of_pos_of_nonneg hN (Nat.cast_nonneg (α := ℝ) (cssMult C P C.barLClass))
    let t := cssLimitingThreshold C P
    have hc : ((cssMult C P C.zeroClass : ℝ) + cssMult C P C.barLClass) * t =
        cssMult C P C.zeroClass := by
      unfold t cssLimitingThreshold
      field_simp
    unfold noisyLimitingMargin
    rw [pow_succ]
    linear_combination (1 - t) ^ C.halfDist * hc
  have hs := signs C P hK hk hx hr ⟨ht.1.le,ht.2⟩
  rw [he] at hs
  have hle := le_of_not_gt fun h => (hs.1 h).not_ge (mul_nonneg hk hq.le)
  refine ⟨hle,fun h => le_antisymm hle (le_of_not_gt fun h' => ?_),fun h => hle.lt_of_ne ?_⟩
  · simpa [h] using hs.2 h'
  · intro hx'
    rw [hx',he] at hr
    exact (mul_pos h hq).ne' hr

end Readout
end
end RenewalQEC.Methods
