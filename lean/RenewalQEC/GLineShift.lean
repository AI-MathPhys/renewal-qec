import RenewalQEC.GLineRate

/-! # G.4. Allowing subexponential changes of either testing weight -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

theorem shift_test (hv : Valid v q r) (hw : Valid w q r) (n : ℕ) (a b c d : ℝ) :
    log (test n v w q r a b)+min (a-c) (b-d) ≤ log (test n v w q r c d) ∧
    log (test n v w q r c d) ≤ log (test n v w q r a b)+max (a-c) (b-d) := by
  let A (z : Word n) := exp (-a)*F v q r z
  let D (z : Word n) := exp (-b)*F w q r (flip z)
  have hm : Comparison.mass A D = test n v w q r a b := rfl
  have ht : Comparison.mass (fun i => exp (a-c)*A i) (fun i => exp (b-d)*D i) =
      test n v w q r c d := by
    simp only [Comparison.mass,A,D,test,← mul_assoc,← exp_add,
      show a-c+ -a = -c by ring,show b-d+ -b = -d by ring]
  have hl := Comparison.corrections (A := A) (B := D)
    (fun i => mul_nonneg (exp_pos _).le (F_pos hv _).le)
    (fun i => mul_nonneg (exp_pos _).le (F_pos hw _).le)
    (test_pos hv hw n a b) (test_pos hv hw n a b) (exp_pos (a-c)) (exp_pos (b-d))
  simpa only [hm,ht,log_exp,div_self (test_pos hv hw n a b).ne',log_one,sub_zero] using hl

theorem changing_test (hv : Valid v q r) (hw : Valid w q r) {B C : ℕ → ℝ} {b c : ℝ}
    (hb : Tendsto (fun n : ℕ => B n/(↑(n+1:ℕ):ℝ)) atTop (𝓝 b))
    (hc : Tendsto (fun n : ℕ => C n/(↑(n+1:ℕ):ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => log (test (n+1) v w q r (B n) (C n))/(↑(n+1:ℕ):ℝ)) atTop
      (𝓝 (rate v w q r b c)) := by
  let d (n : ℕ) := (↑(n+1:ℕ):ℝ)
  have hp (n) : 0 < d n := by unfold d; positivity
  have ht : Tendsto (fun n => log (test (n+1) v w q r (d n*b) (d n*c))/d n) atTop
      (𝓝 (rate v w q r b c)) := (line_overlap hv hw b c).comp (tendsto_add_atTop_nat 1)
  have h1 := (tendsto_const_nhds (x := b)).sub hb
  have h2 := (tendsto_const_nhds (x := c)).sub hc
  have hl := ht.add (h1.min h2)
  have hu := ht.add (h1.max h2)
  simp only [sub_self,min_self,max_self,add_zero] at hl hu
  have hs (n : ℕ) := shift_test hv hw (n+1) (d n*b) (d n*c) (B n) (C n)
  have he (n : ℕ) (s u : ℝ) : (d n*s-u)/d n = s-u/d n := by
    rw [sub_div,mul_div_cancel_left₀ _ (hp n).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_ <;> intro n
  · simpa only [add_div,← min_div_div_right (hp n).le,he] using
      div_le_div_of_nonneg_right (hs n).1 (hp n).le
  simpa only [add_div,← max_div_div_right (hp n).le,he] using
    div_le_div_of_nonneg_right (hs n).2 (hp n).le

end
end RenewalQEC.Distance.Surface.Line
