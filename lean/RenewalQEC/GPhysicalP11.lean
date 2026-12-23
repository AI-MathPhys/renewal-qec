import RenewalQEC.GLengthCount
import RenewalQEC.GSignInputs

/-! # G.5. P11 on the physical odd square with no path or comparison hypotheses -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem contacts_exp (m : ℕ) (p : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) :
    localFactor p q ^ (2*m) ≤ exp (((side m:ℝ)-1)*(15*√p/Surface.bridge q)) := by
  have he : (side m:ℝ)-1 = (↑(2*m:ℕ):ℝ) := by unfold side; push_cast; ring
  rw [he,exp_nat_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans (localFactor_one p hq))
    (by unfold localFactor; rw [add_comm]; exact add_one_le_exp _) _

theorem physical_P11 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hp : p ≤ 1/16) (hr : r ≤ p) (hq : q ∈ Set.Ioc (0:ℝ) (1/2))
    (ha : v ≤ 0.75) (hb : w ≤ 0.75) (hx : pathRatio (√p) < 1) (m : ℕ) :
    let ratio := H m p v w q r (1/2) / Line.H (side m) v w q 0 (1/2)
    1 ≤ ratio ∧ ratio ≤ exp (256*√p/(0.15*Surface.bridge q^2)+(side m:ℝ)*kappa (√p) (√r) q) := by
  have hs : 1 ≤ (side m:ℝ) := by exact_mod_cast (show 1 ≤ side m by unfold side; omega)
  have hc := Line.bridge_range hq
  have h0 := Line.H_pos (reference h hq) (reference {h with recur := hw} hq) (side m) (1/2)
  have hl := lower_H h hw hq (show (1/2:ℝ) ∈ rangeT by constructor <;> norm_num) m
  refine P11 (sqrt_nonneg p) hs hc.1 hx h0 hl (Fintype.card (Pos m)-1)
    (fun i => ((level m (i+2)).card:ℝ)) (fun i _ => by dsimp only; exact_mod_cast long_count m i) ?_
  have nn := zero_le_one.trans (localFactor_one p hq)
  refine (assigned_sum h hw hp hq ha hb assignments (covers_all m)).trans ?_
  refine (mul_le_mul_of_nonneg_left (all_charges h hr m) (mul_nonneg h0.le
    (pow_nonneg nn _))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  refine (mul_le_mul_of_nonneg_right (contacts_exp m p hq) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,weightFlip,← mul_div_assoc (side m:ℝ) (2*√r/0.15) (Surface.bridge q^2)]
  dsimp only
  linarith only [length_budget m p q]

end
end RenewalQEC.Distance.Surface.Square.Column
