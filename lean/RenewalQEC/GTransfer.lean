import RenewalQEC.GSigns
import RenewalQEC.GMenu

/-! # G.5. Removing the finite edge correction in (P11) and normalizing the rates -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Filter Topology

theorem path_limit {d H L : ℕ → ℝ} {f l c k : ℝ} (hd : Tendsto d atTop atTop)
    (hd' : ∀ n, 0 < d n) (hh : ∀ n, 0 < H n) (hl : ∀ n, 0 < L n)
    (hs : Tendsto (fun n => log (H n)/d n) atTop (𝓝 f))
    (ht : Tendsto (fun n => log (L n)/d n) atTop (𝓝 l))
    (h : ∀ᶠ n in atTop, 1 ≤ H n/L n ∧ H n/L n ≤ exp (c+d n*k)) :
    l ≤ f ∧ f ≤ l+k := by
  have hc := (tendsto_const_nhds (x := c)).div_atTop hd
  have hu := (ht.add hc).add (tendsto_const_nhds (x := k))
  rw [add_zero] at hu
  constructor
  · refine le_of_tendsto_of_tendsto ht hs ?_
    filter_upwards [h] with n hn
    exact div_le_div_of_nonneg_right (log_le_log (hl n) ((one_le_div (hl n)).mp hn.1)) (hd' n).le
  · refine le_of_tendsto_of_tendsto hs hu ?_
    filter_upwards [h] with n hn
    have he := (log_le_iff_le_exp (div_pos (hh n) (hl n))).mpr hn.2
    rw [log_div (hh n).ne' (hl n).ne'] at he
    change log (H n)/d n ≤ log (L n)/d n+c/d n+k
    rw [← add_div,div_le_iff₀ (hd' n),add_mul,div_mul_cancel₀ _ (hd' n).ne']
    linarith

def normalized (f : ℝ → ℝ) (b c t : ℝ) := f t-t*b-(1-t)*c

theorem square_transfer {f l : ℝ → ℝ} {b c v w k t u : ℝ}
    (ht : t ∈ rangeT) (_hu : u ∈ rangeT) (hs : IsMinOn (normalized f b c) rangeT t)
    (hl : IsMinOn (normalized l v w) rangeT u)
    (hb : v ≤ b ∧ b ≤ v+k) (hc : w ≤ c ∧ c ≤ w+k)
    (hf : ∀ s ∈ rangeT, l s ≤ f s) (hh : f (1/2) ≤ l (1/2)+k) :
    exp (-k)*exp (normalized l v w u) ≤ exp (normalized f b c t) ∧
    exp (normalized f b c t) ≤ exp k * exp (l (1/2))/√(exp v*exp w) := by
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ht
  have h1 := hl ht
  have h2 := hs (show (1:ℝ)/2 ∈ rangeT from ⟨by norm_num,by norm_num⟩)
  change normalized l v w u ≤ normalized l v w t at h1
  change normalized f b c t ≤ normalized f b c (1/2) at h2
  unfold normalized at *
  constructor
  · rw [← exp_add,exp_le_exp]
    linarith only [h1,hf t ht,mul_le_mul_of_nonneg_left hb.2 ht'.1,
      mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.mpr ht'.2)]
  · rw [← exp_add,← exp_add,Real.sqrt_eq_rpow,← Real.exp_mul,← exp_sub,exp_le_exp]
    linarith only [h2,hh,hb.1,hc.1]

end
end RenewalQEC.Distance.Surface
