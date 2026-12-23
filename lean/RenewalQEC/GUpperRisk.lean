import RenewalQEC.GSelectMenu

/-! # G.5. Upper comparison for arbitrary exponential weights -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {p v w q r t b c : ℝ} {B C : ℕ → ℝ}

theorem weighted_pos (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ) (a d : ℝ) : 0 < weighted m p v w q r a d := by
  have h' : Params p w q r := {h with recur := hw}
  have he : ∃ o : Out m, 0 < mass p v q r o := by
    by_contra! hn
    have ht := sum_nonpos (s := univ) (fun o _ => hn o)
    rw [mass_one] at ht
    norm_num at ht
  obtain ⟨o,ho⟩ := he
  exact sum_pos' (fun i _ => le_min (mul_nonneg (exp_pos _).le (mass_nonneg h _))
    (mul_nonneg (exp_pos _).le (mass_nonneg h' _)))
    ⟨o,mem_univ _,lt_min (mul_pos (exp_pos _) ho)
      (mul_pos (exp_pos _) ((common_support h hw o).mp ho))⟩

theorem weighted_upper (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ) (a d : ℝ) (ht : t ∈ rangeT) :
    log (weighted m p v w q r a d)/(side m:ℝ) ≤
      normalized (logTilt m p v w q r) (a/(side m:ℝ)) (d/(side m:ℝ)) t := by
  have he : weighted m p v w q r a d ≤ exp (-(t*a+(1-t)*d))*H m p v w q r t := by
    unfold weighted H SuppG.moment
    rw [mul_sum]
    refine sum_le_sum fun o _ => ?_
    have ha := mass_nonneg h o
    have hb := mass_nonneg {h with recur := hw} (opposite o)
    refine (between ht (mul_nonneg (exp_pos (-a)).le ha)
      (mul_nonneg (exp_pos (-d)).le hb)).1.trans_eq ?_
    rw [weight,mul_rpow (exp_pos _).le ha,mul_rpow (exp_pos _).le hb,
      rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),log_exp,log_exp,
      mul_mul_mul_comm,← exp_add]
    ring_nf
  have hu := log_le_log (weighted_pos h hw m a d) he
  rw [log_mul (exp_pos _).ne' (H_pos h hw ht m).ne',log_exp] at hu
  refine (div_le_div_of_nonneg_right hu (Nat.cast_nonneg (side m))).trans_eq ?_
  unfold normalized logTilt normLog
  ring

theorem upper_rate (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (hb : Tendsto (fun m => B m/(side m:ℝ)) atTop (𝓝 b))
    (hc : Tendsto (fun m => C m/(side m:ℝ)) atTop (𝓝 c))
    (ht : t ∈ rangeT) {z : ℝ} (hz : normalized (ceiling p v w q r) b c t < z) :
    ∀ᶠ m in atTop, log (weighted m p v w q r (B m) (C m))/(side m:ℝ) < z := by
  have hu := ((physical_P4 h hw hq hh hr ht).sub (hb.const_mul t)).sub (hc.const_mul (1-t))
  filter_upwards [hu.eventually_lt_const hz] with m hm
  exact (weighted_upper h hw m _ _ ht).trans_lt hm

end
end RenewalQEC.Distance.Surface.Square
