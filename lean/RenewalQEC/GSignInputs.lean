import RenewalQEC.GActualTransfer

/-! # G.5. Only the finite upper bounds actually used for each sign -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def finiteUpper (v w q : ℝ) := Upper (1/10^16) v w q (1/10^20)
  (256*(1/10^8)/(0.15*Surface.bridge q^2)) (perturb q)

theorem trial_upper (hw : w ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) (1/2))
    (hf : finiteUpper 0.03 w q) :
    exp (exampleGamma w q) ≤ exp (perturb q)*halfRatio 0.03 w q := by
  obtain ⟨hp,hl,hh,hr⟩ := tiny_bulk
  have hv : (0.03:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hm : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hq.1,by linarith [hq.2]⟩
  have h : Params (1/10^16) 0.03 q (1/10^20) := ⟨hp,hv,⟨hm.1.le,hm.2.le⟩,hl⟩
  have ht : (1/2:ℝ) ∈ rangeT := by constructor <;> norm_num
  obtain ⟨t,_,hn,he⟩ := gamma_at h hw hm hh hr
  have h0 := lower_limit h hv hq hh hr ht
  have h1 := lower_limit {h with recur := hw} hw hq hh hr ht
  have h2 := (half_comparison h hw hq hh hr hf).2
  have ht' : gammaObj (1/10^16) 0.03 w q (1/10^20) t ≤ gammaObj (1/10^16) 0.03 w q (1/10^20) (1/2) :=
    hn ht
  rw [exampleGamma,he,halfRatio,← mul_div_assoc,Line.L,Line.L,Line.L,← exp_add,← exp_add,
    sqrt_eq_rpow,← exp_mul,← exp_sub,exp_le_exp]
  unfold gammaObj normalized at *
  linarith only [ht',h0,h1,h2]

theorem trial_lower (hw : w ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) (1/2))
    (h1 : finiteUpper 0.03 0.03 q) (h2 : finiteUpper w w q) :
    exp (-perturb q)*Line.B 0.03 w q 0 ≤ exp (exampleGamma w q) := by
  obtain ⟨hp,hl,hh,hr⟩ := tiny_bulk
  have hv : (0.03:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hm : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hq.1,by linarith [hq.2]⟩
  have h : Params (1/10^16) 0.03 q (1/10^20) := ⟨hp,hv,⟨hm.1.le,hm.2.le⟩,hl⟩
  obtain ⟨t,ht,_,he⟩ := gamma_at h hw hm hh hr
  obtain ⟨u,_,hn,hf⟩ := Line.rate_at (reference h hq) (reference {h with recur := hw} hq)
    (Line.slope 0.03 0.03 q 0 (1/2)) (Line.slope w w q 0 (1/2))
  have h0 := (half_comparison h hv hq hh hr h1).2
  have h3 := (half_comparison {h with recur := hw} hw hq hh hr h2).2
  have h4 := lower_limit h hw hq hh hr ht
  have hn' : normalized (Line.slope 0.03 w q 0) (Line.slope 0.03 0.03 q 0 (1/2))
      (Line.slope w w q 0 (1/2)) u ≤ normalized (Line.slope 0.03 w q 0)
      (Line.slope 0.03 0.03 q 0 (1/2)) (Line.slope w w q 0 (1/2)) t := hn ht
  rw [exampleGamma,he,Line.B,Line.gamma,hf,← exp_add,exp_le_exp]
  unfold gammaObj normalized at *
  have h5 : t ∈ Set.Icc (0:ℝ) 1 := ht
  linarith only [hn',h4,mul_le_mul_of_nonneg_left h0 h5.1,mul_le_mul_of_nonneg_left h3
    (sub_nonneg.mpr h5.2)]

theorem transition
    (h1 : finiteUpper 0.03 0.30 0.001) (h2 : finiteUpper 0.03 0.03 0.008)
    (h3 : finiteUpper 0.30 0.30 0.008) (h4 : finiteUpper 0.03 0.75 0.008)
    (ha : halfRatio 0.03 0.30 0.001 < 0.99917) (hb : 1.00028 < Line.B 0.03 0.30 0.008 0)
    (hc : halfRatio 0.03 0.75 0.008 < 0.988) :
    (exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) ∧
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) := by
  have h := signs (exp_pos _).le (exp_pos _).le
    (trial_upper (by constructor <;> norm_num) (by constructor <;> norm_num) h1)
    (trial_lower (by constructor <;> norm_num) (by constructor <;> norm_num) h2 h3)
    (trial_upper (by constructor <;> norm_num) (by constructor <;> norm_num) h4) ha hb hc
  exact ⟨h,physical_crossings h⟩

end
end RenewalQEC.Distance.Surface.Square.Column
