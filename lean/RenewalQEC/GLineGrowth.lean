import RenewalQEC.GLineCrossing

/-! # G.4. Exponential lower bound when the line comparison base exceeds one -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


theorem growth (hv : Valid v q r) (hw : Valid w q r) {a : ℝ}
    (ha : 1 < a) (hb : a < B v w q r) :
    ∀ᶠ n in atTop, a^(n+1) < risk n v w q r := by
  have hp := zero_lt_one.trans ha
  have hg := (log_lt_iff_lt_exp hp).mpr hb
  have h := (relative_limit hv hw).1
  rw [max_eq_right ((log_pos ha).trans hg).le] at h
  have hl := (tendsto_const_nhds (x := log a)).add
    ((tendsto_const_nhds (x := log 2)).div_atTop d_large)
  rw [add_zero] at hl
  filter_upwards [hl.eventually_lt h hg] with n hn
  have hm : log (a^(n+1)*2)/d n < log (1+risk n v w q r)/d n := by
    rw [log_mul (by positivity) (by norm_num),log_pow,add_div,
      show ((↑(n+1:ℕ):ℝ)*log a)/d n = log a by
        rw [show (↑(n+1:ℕ):ℝ) = d n from rfl,mul_div_cancel_left₀ _ (d_pos n).ne']]
    exact hn
  have hs := (log_lt_log_iff (by positivity : 0 < a^(n+1)*2)
    (add_pos_of_pos_of_nonneg zero_lt_one (risk_nn hv hw n))).mp
    ((div_lt_div_iff_of_pos_right (d_pos n)).mp hm)
  linarith [show 1 ≤ a^(n+1) from one_le_pow₀ ha.le]

end
end RenewalQEC.Distance.Surface.Line
