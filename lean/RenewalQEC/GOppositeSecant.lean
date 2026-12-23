import RenewalQEC.GLineCrossing
import Mathlib.Analysis.Convex.Slope

/-! # G.4. Opposite secants on a single lower-grid comparison -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

theorem secant_bound {f : ℝ → ℝ} {a b c : ℝ} (hf : ConvexOn ℝ rangeT f)
    (ha : a ∈ rangeT) (hc : c ∈ rangeT) (hab : a < b) (hbc : b < c)
    (he : b-a = c-b) (hl : f b ≤ f a) (hr : f b ≤ f c) (ht : t ∈ rangeT) :
    2*f b - max (f a) (f c) ≤ f t := by
  rcases lt_or_ge t a with h|h
  · have hm := hf.slope_mono_adjacent ht
      (show b ∈ rangeT from ⟨ha.1.trans hab.le,hbc.le.trans hc.2⟩) h hab
    have hh := (div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr hab)).mp hm
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_pos.mpr h).le
    have hs := nonpos_of_mul_nonpos_left (hh.trans hn) (sub_pos.mpr hab)
    linarith [le_max_left (f a) (f c)]
  rcases lt_or_ge c t with h'|h'
  · have hm := hf.slope_mono_adjacent
      (show b ∈ rangeT from ⟨ha.1.trans hab.le,hbc.le.trans hc.2⟩) ht hbc h'
    have hh := (div_le_div_iff₀ (sub_pos.mpr hbc) (sub_pos.mpr h')).mp hm
    have hn := mul_nonneg (sub_nonneg.mpr hr) (sub_pos.mpr h').le
    have hs := nonneg_of_mul_nonneg_left (hn.trans hh) (sub_pos.mpr hbc)
    linarith [le_max_right (f a) (f c)]
  rcases lt_trichotomy t b with hx|rfl|hx
  · have hh := (div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hbc)).mp
      (hf.slope_mono_adjacent ht hc hx hbc)
    have hs := hh.trans (mul_le_mul_of_nonneg_left (show b-t ≤ c-b by linarith)
      (sub_nonneg.mpr hr))
    have hy := le_of_mul_le_mul_right hs (sub_pos.mpr hbc)
    linarith [le_max_right (f a) (f c)]
  · linarith [le_max_right (f a) (f c)]
  have hh := (div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hx)).mp
    (hf.slope_mono_adjacent ha ht hab hx)
  have hs := (mul_le_mul_of_nonpos_left (show t-b ≤ b-a by linarith)
    (sub_nonpos.mpr hl)).trans hh
  have hy := le_of_mul_le_mul_right hs (sub_pos.mpr hab)
  linarith [le_max_left (f a) (f c)]

theorem noisy_secant {f : ℝ → ℝ} (hf : ConvexOn ℝ rangeT f)
    (ha : f (131/256) ∈ Set.Icc (1.00047193:ℝ) 1.00047195)
    (hb : f (132/256) ∈ Set.Icc (1.00032516:ℝ) 1.00032518)
    (hc : f (133/256) ∈ Set.Icc (1.00033462:ℝ) 1.00033465)
    (ht : t ∈ rangeT) : 1.00017837 ≤ f t := by
  have hm := secant_bound (a := 131/256) (b := 132/256) (c := 133/256) hf
    (by norm_num [rangeT]) (by norm_num [rangeT]) (by norm_num) (by norm_num)
    (by norm_num) (by linarith [hb.2,ha.1]) (by linarith [hb.2,hc.1]) ht
  have hu := max_le ha.2 (hc.2.trans (by norm_num : (1.00033465:ℝ) ≤ 1.00047195))
  linarith [hb.1]


end
end RenewalQEC.Distance.Surface.Line
