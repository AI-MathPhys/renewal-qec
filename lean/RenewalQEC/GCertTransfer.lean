import RenewalQEC.GCertRate

/-! # G.4–G.5. Transfer exact integer rate bounds to the localized square -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

open Square Square.Column

theorem ratio_lt {a b c d x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (hs : c^2 < d^2*(a*b)) (hx : a ≤ x) (hy : b ≤ y) (hz : z ≤ c) :
    z / √(x*y) < d := by
  have hh : c < d * √(a*b) := by
    have hn : 0 < d * √(a*b) := by positivity
    apply lt_of_pow_lt_pow_left₀ 2 hn.le
    rwa [mul_pow,sq_sqrt (mul_pos ha hb).le]
  exact lt_of_le_of_lt (div_le_div₀ hc hz (sqrt_pos_of_pos (mul_pos ha hb))
    (sqrt_le_sqrt (mul_le_mul hx hy hb.le (ha.le.trans hx))))
    ((div_lt_iff₀ (sqrt_pos_of_pos (mul_pos ha hb))).mpr hh)

theorem high_recurrence (h : halfRatio 0.03 0.75 0.008 < 0.988) :
    exp (exampleGamma 0.75 0.008) < 0.98801 := by
  have hf : finiteUpper 0.03 0.75 0.008 :=
    example_upper (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by norm_num) (by norm_num) (by constructor <;> norm_num)
  have ht := trial_upper (by constructor <;> norm_num) (by constructor <;> norm_num) hf
  have hk : perturb 0.008 < 0.000007 := scale_checks.2.2.2.2.2.2
  exact upper_transfer (exp_pos _).le ht (by linarith) (by linarith)

theorem low_recurrence (h : halfRatio 0.03 0.30 0.001 < 0.99917) :
    exp (exampleGamma 0.30 0.001) < 0.99931 := by
  have hf : finiteUpper 0.03 0.30 0.001 :=
    example_upper (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by norm_num) (by norm_num) (by constructor <;> norm_num)
  have ht := trial_upper (by constructor <;> norm_num) (by constructor <;> norm_num) hf
  have hk : perturb 0.001 < 0.00014 := scale_checks.2.2.2.2.2.1
  refine upper_transfer (exp_pos _).le ht (h.trans_le ?_) (by linarith)
  norm_num [perturb,kappa,pathRatio,bridge]


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
