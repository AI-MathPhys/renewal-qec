import RenewalQEC.GRectP5

/-! # G.5. A single one-sided rate, uniform over the entire tilt interval -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {p v w q r : ℝ}

def upperConstant (C : ℕ) (B : ℝ) := 2*(2+6*(C:ℝ))+1+2*|B|/log 2

theorem overhead_rate (C : ℕ) (B : ℝ) (m : ℕ) (hm : 14 ≤ side m) :
    overhead C B m ≤ upperConstant C B * log (side m:ℝ) / √(side m:ℝ) := by
  let d := (side m:ℝ)
  have hd : 14 ≤ d := by unfold d;exact_mod_cast hm
  have hp : 0 < d := by linarith
  have hh : 1 ≤ √d := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have h0 : 0 < log 2 := log_pos (by norm_num)
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ d)
  have h1 : log (14*d) ≤ 2*log d := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ) < 14) hd]
  have h2 : log 2 ≤ √d*log d := hl.trans (le_mul_of_one_le_left (h0.le.trans hl) hh)
  have h3 : 2*B ≤ 2*|B|/log 2 * log d := by
    calc
      _ ≤ 2*|B| := by linarith [le_abs_self B]
      _ = 2*|B|/log 2 * log 2 := (div_mul_cancel₀ _ h0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have h4 := (log_count m C).trans (mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ (2+6*(C:ℝ))*√d))
  unfold overhead
  change (_ + log 2 + 2*B*√d)/d ≤ upperConstant C B * log d / √d
  have e : upperConstant C B * log d / √d = upperConstant C B * log d * √d / d := by
    rw [div_eq_div_iff (sqrt_pos.mpr hp).ne' hp.ne',mul_assoc _ (√d),← sq,sq_sqrt hp.le]
  rw [e,upperConstant]
  apply div_le_div_of_nonneg_right _ hp.le
  change log _ ≤ (2+6*(C:ℝ))*√d*(2*log d) at h4
  linarith only [h4,h2,mul_le_mul_of_nonneg_right h3 (sqrt_nonneg d)]

theorem all_rectangles_upper (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 14 ≤ side m → ∀ t ∈ Set.Icc (0:ℝ) 1,
      normLog m p v w r t q ≤
        sSup (Set.range (fun T : Rect.Window p v w q r => T.g t)) +
        K * log (side m:ℝ) / √(side m:ℝ) := by
  obtain ⟨C,B,he⟩ := finite_upper h hw hh hr
  obtain ⟨T⟩ := block_exists h hw hh hr
  have h0 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨upperConstant C B,by unfold upperConstant;positivity,fun m hm t ht => ?_⟩
  have hn : (Set.range (fun W : Rect.Window p v w q r => W.g t)).Nonempty :=
    ⟨_,Rect.whole T,rfl⟩
  rw [(Rect.envelope h hw hh hr ht).csSup_eq hn]
  exact (he m t ht).trans (add_le_add_right (overhead_rate C B m hm) _)

end
end RenewalQEC.Distance.Surface.Square
