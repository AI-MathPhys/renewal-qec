import RenewalQEC.GFourLifts
import RenewalQEC.GPhysicalRates

/-! # D.4. Finite-distance log correction for the actual square-patch masses. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {p v w q r : ℝ}

theorem patch_correction (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) (hz : 0 < Z m p v w q r) :
    let a := singleCost m p v q r
    let b := singleCost m p w q r
    let k := crossCost m p v w q r
    let c := log (crossMass m p v w q r/(2*Z m p v w q r))
    min a b - k ≤ c ∧ c ≤ max a b - k := by
  have h' : Params p w q r := {h with recur := hw}
  let A (o : Out m) := exp (-log (affinity m p v q r))*mass p v q r o
  let B (o : Out m) := exp (-log (affinity m p w q r))*mass p w q r (opposite o)
  let a := affinity m p v q r/(2*optimal m p v q r)
  let b := affinity m p w q r/(2*optimal m p w q r)
  have ha : 0 < a := div_pos (affinity_pos h m) (mul_pos (by norm_num) (optimal_pos h hq m))
  have hb : 0 < b := div_pos (affinity_pos h' m) (mul_pos (by norm_num) (optimal_pos h' hq m))
  have hA (o) : 0 ≤ A o := mul_nonneg (exp_pos _).le (mass_nonneg h _)
  have hB (o) : 0 ≤ B o := mul_nonneg (exp_pos _).le (mass_nonneg h' _)
  have hm : 0 < Comparison.mass A B := weighted_pos h hw m _ _
  let u := Comparison.mass (fun i => a*A i) (fun i => b*B i)
  have hp : 0 < u := (mul_pos (lt_min ha hb) hm).trans_le (Comparison.rescale hA hB ha hb).1
  have eq : u = crossMass m p v w q r/2 := by
    unfold u Comparison.mass crossMass Comparison.U
    rw [Fintype.sum_prod_type,sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [div_eq_mul_one_div, mul_comm (min _ _),mul_min_of_nonneg _ _ (by norm_num)]
    have step (x y z : ℝ) (hx : 0 < x) :
        x/(2*y)*(exp (-log x)*z) = 1/2*(z/y) := by
      rw [exp_neg,exp_log hx]
      field_simp
    exact congrArg₂ min (step _ _ _ (affinity_pos h m)) (step _ _ _ (affinity_pos h' m))
  have hh := Comparison.corrections hA hB hm hz ha hb
  change log _ + min (log a) (log b) - crossCost m p v w q r ≤ log u ∧
    log u ≤ log _ + max (log a) (log b) - crossCost m p v w q r at hh
  dsimp only
  rw [show crossMass m p v w q r/(2*Z m p v w q r) = crossMass m p v w q r/2/Z m p v w q r by ring,← eq,log_div hp.ne' hz.ne']
  unfold singleCost
  change min (log a) (log b) - _ ≤ _ ∧ _ ≤ max (log a) (log b) - _
  constructor <;> linarith [hh.1,hh.2]

end
end RenewalQEC.Distance.Surface.Square
