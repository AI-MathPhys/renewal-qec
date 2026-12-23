import RenewalQEC.GRowRounding
import RenewalQEC.GDyadic

/-! # G.4. Successive rounded weighted averages, including the initial divisions -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}

variable (R : Rounded)

theorem rounded_div (ha : 0 ≤ a) (hb : 0 < b) :
    Within (3*unit) (R.op (R.op a/R.op b)) (a/b) := by
  have hh := (R.round ha).div (R.round hb.le) hb
  exact ((R.round hh.left).trans hh).widen (by linarith)

def approximate (R : Rounded) (x y : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, u => u
  | n+1, m, u => approximate R x y n (m/2)
    (R.op (√(R.op (u*(if m%2 = 1 then x else y)))))

theorem power_error {X Y U : ℝ} (hx : Within (3*unit) X x)
    (hy : Within (3*unit) Y y) (hu : Within (6*unit) U u) (n m : ℕ) :
    Within (6*unit) (approximate R X Y n m U) (run x y n m u) := by
  induction n generalizing m U u with
  | zero => exact hu
  | succ n ih =>
    rw [approximate,run]
    apply ih
    have hh : Within (3*unit) (if m%2 = 1 then X else Y) (if m%2 = 1 then x else y) :=
      by split <;> assumption
    have hm := hu.mul hh
    have hs := ((R.round hm.left).trans hm).sqrt
    exact ((R.round hs.left).trans hs).widen (by linarith)

theorem eight_rounded (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (m : ℕ) (hm : m < 256) :
    let X := R.op (R.op a/R.op d)
    let Y := R.op (R.op b/R.op d)
    Within (6*unit) (approximate R X Y 8 m Y)
      (Surface.weight ((m:ℝ)/256) (a/d) (b/d)) := by
  intro X Y
  rw [← eight (div_pos ha hd) (div_pos hb hd) m hm]
  have hh := rounded_div R hb.le hd
  exact power_error R (rounded_div R ha.le hd) hh (hh.widen (by linarith [unit_pos])) 8 m

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
