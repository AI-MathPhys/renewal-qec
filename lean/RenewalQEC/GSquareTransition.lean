import RenewalQEC.GPhysicalP11

/-! # G.5. Normalized physical bounds and both crossings from the three line inputs -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}
open Filter

theorem physical_transfer (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hp : p ≤ 1/16) (hr : r ≤ p) (hq : q ∈ Set.Ioc (0:ℝ) (1/2))
    (ha : v ≤ 0.75) (hb : w ≤ 0.75) (hx : pathRatio (√p) < 1)
    (hh : bulk p r < 1/2) (hu : rho p r < 1) :
    exp (-kappa (√p) (√r) q)*Line.B v w q 0 ≤ exp (gamma p v w q r) ∧
      exp (gamma p v w q r) ≤ exp (kappa (√p) (√r) q)*halfRatio v w q :=
  transfer (C := 256*√p/(0.15*Surface.bridge q^2)) h hw hq hh hu
    (Eventually.of_forall fun m => (physical_P11 h h.recur hp hr hq ha ha hx m).2)
    (Eventually.of_forall fun m => (physical_P11 {h with recur := hw} hw hp hr hq hb hb hx m).2)
    (Eventually.of_forall fun m => (physical_P11 h hw hp hr hq ha hb hx m).2)

theorem example_upper (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ha : v ≤ 0.75) (hb : w ≤ 0.75) (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) :
    finiteUpper v w q := by
  have h : Params (1/10^16) v q (1/10^20) :=
    ⟨tiny_bulk.1,hv,⟨hq.1.le,by linarith [hq.2]⟩,tiny_bulk.2.1⟩
  have hp : √((1:ℝ)/10^16) = 1/10^8 :=
    (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr scale_checks.1.symm
  have hr : √((1:ℝ)/10^20) = 1/10^10 :=
    (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr scale_checks.2.1.symm
  have hx := scale_checks.2.2.1
  rw [← hp] at hx
  refine Eventually.of_forall fun m => ?_
  have he := (physical_P11 h hw (by norm_num) (by norm_num) hq ha hb hx m).2
  rw [hp,hr] at he
  exact he

theorem from_line_signs
    (ha : halfRatio 0.03 0.30 0.001 < 0.99917) (hb : 1.00028 < Line.B 0.03 0.30 0.008 0)
    (hc : halfRatio 0.03 0.75 0.008 < 0.988) :
    (exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) ∧
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) := by
  refine transition ?_ ?_ ?_ ?_ ha hb hc <;>
    apply example_upper <;> norm_num [Set.mem_Ioo,Set.mem_Ioc]

end
end RenewalQEC.Distance.Surface.Square.Column
