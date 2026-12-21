import RenewalQEC.DistancePlateauModel

/-! # Supplement A. Bounding the leading contribution of each path

Use natural numbers in units of 1/64. Lower paths replace c by 1 and
truncate diverging terms from below. An upper path is usable when no
term diverges or contains a positive power of c with nonzero coefficient.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau


def lo (w : ℕ) (y : Obs) (b : Bool) (x : Path) :=
  if degree y b x < 2 then 64 * score w y b x
  else if degree y b x = 2 then score w y b x else 0

def cap (w : ℕ) (y : Obs) (b : Bool) (x : Path) :=
  if degree y b x < 2 then 4096
  else if degree y b x = 2 ∧ flips y x ≠ 0 ∧ score w y b x ≠ 0 then 4096
  else lo w y b x

def rowLo (w : ℕ) (y : Obs) (b : Bool) := ∑ x, lo w y b x
def rowCap (w : ℕ) (y : Obs) (b : Bool) := ∑ x, cap w y b x

def scaledPath (c : ℝ) (v : ℝ → ℝ) (y : Obs) (b : Bool) (x : Path) (p : ℝ) :=
  history (source 2 p (v p)) (c*p) y b x / p^2

def clipped (c : ℝ) (v : ℝ → ℝ) (y : Obs) (b : Bool) (x : Path) (p : ℝ) :=
  p^(degree y b x-2) * (if degree y b x < 2 then 64 else 1) * weight c p (v p) y b x

theorem clip_le (c : ℝ) (v : ℝ → ℝ) (y : Obs) (b : Bool) (x : Path)
    (p : ℝ) (hp : 0 < p) (hs : p ≤ 1/64) (hw : 0 ≤ weight c p (v p) y b x) :
    clipped c v y b x p ≤ scaledPath c v y b x p := by
  rw [scaledPath,factorization,clipped,le_div_iff₀ (by positivity)]
  rw [mul_right_comm _ (weight _ _ _ _ _ _)]
  refine mul_le_mul_of_nonneg_right ?_ hw
  split
  · rename_i h
    rw [Nat.sub_eq_zero_of_le h.le,pow_zero,one_mul]
    have he : 64*p^2 ≤ p := by nlinarith
    interval_cases degree y b x <;> norm_num <;> linarith
  · rename_i h
    rw [mul_one,← pow_add,Nat.sub_add_cancel (le_of_not_gt h)]

theorem weight_limit (c : ℝ) {v : ℝ → ℝ} {w : ℕ} (hw : w ≤ 4)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (w/4:ℝ))) (y : Obs) (b : Bool) (x : Path) :
    Tendsto (fun p => weight c p (v p) y b x) (𝓝[>] 0)
      (𝓝 ((score w y b x : ℝ)/64*c^(flips y x))) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [← zero_weight c w hw]
  unfold weight
  apply Tendsto.mul
  · apply tendsto_finsetProd
    intro i _
    unfold siteFactor
    split_ifs <;> first | exact tendsto_const_nhds | exact hv | exact hv.const_sub 1 |
      exact ((hp.const_mul 2).const_sub 1).sub (hp.mul (hv.const_sub 1))
  · apply tendsto_finsetProd
    intro j _
    apply tendsto_finsetProd
    intro i _
    split_ifs
    · exact (hp.const_mul c).const_sub 1
    · exact tendsto_const_nhds

theorem clip_limit {c : ℝ} (hc : 1 ≤ c) {v : ℝ → ℝ} {w : ℕ} (hw : w ≤ 4)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (w/4:ℝ))) (y : Obs) (b : Bool) (x : Path) :
    ∃ l : ℝ, Tendsto (clipped c v y b x) (𝓝[>] 0) (𝓝 l) ∧ (lo w y b x : ℝ)/64 ≤ l ∧
      (cap w y b x < 4096 → l = (lo w y b x : ℝ)/64 ∧ clipped c v y b x =ᶠ[𝓝[>] 0]
        scaledPath c v y b x) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := ((hp.pow (degree y b x-2)).mul_const
    (if degree y b x < 2 then 64 else 1)).mul (weight_limit c hw hv y b x)
  refine ⟨_,ht,?_,?_⟩
  · have hh := one_le_pow₀ (n := flips y x) hc
    unfold lo
    rcases lt_trichotomy (degree y b x) 2 with h|h|h
    · rw [if_pos h,if_pos h,Nat.sub_eq_zero_of_le h.le,pow_zero]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (score w y b x))]
    · rw [if_neg (not_lt.mpr h.ge),if_pos h,if_neg (not_lt.mpr h.ge),h]
      simp only [Nat.sub_self,pow_zero,one_mul]
      exact le_mul_of_one_le_right (by positivity) hh
    · simp [not_lt.mpr h.le,h.ne',zero_pow (by omega : degree y b x - 2 ≠ 0)]
  · intro h
    have hd : 2 ≤ degree y b x := by
      by_contra! g
      simp [cap,g] at h
    constructor
    · by_cases he : degree y b x = 2
      · have he' : flips y x = 0 ∨ score w y b x = 0 := by
          by_contra! hg
          simp [cap,he,hg] at h
        rcases he' with hf|hf <;> simp [lo,he,hf]
      · simp [lo,he,not_lt.mpr hd,zero_pow (by omega : degree y b x - 2 ≠ 0)]
    · filter_upwards [self_mem_nhdsWithin] with p hp'
      have h0 : 0 < p := hp'
      rw [clipped,scaledPath,factorization,if_neg (not_lt.mpr hd),mul_one,
        pow_sub₀ _ h0.ne' hd]
      ring

end Plateau

end
end RenewalQEC.Distance
