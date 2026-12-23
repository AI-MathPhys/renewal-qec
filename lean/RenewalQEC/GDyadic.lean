import RenewalQEC.GGridCrossings

/-! # G.4. Exact real meaning of the successive square roots in limits.c -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}

def run (x y : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, u => u
  | n+1, m, u => run x y n (m/2) (√(u*(if m%2 = 1 then x else y)))

def blend (x y u : ℝ) := x^u*y^(1-u)

theorem blend_pos (hx : 0 < x) (hy : 0 < y) (u : ℝ) : 0 < blend x y u :=
  mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)

theorem log_blend (hx : 0 < x) (hy : 0 < y) (u : ℝ) :
    log (blend x y u) = u*log x + (1-u)*log y := by
  rw [blend,log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne',
    log_rpow hx,log_rpow hy]

theorem root_bit (hx : 0 < x) (hy : 0 < y) (m : ℕ) (u : ℝ) :
    √(blend x y u*(if m%2 = 1 then x else y)) = blend x y ((u+(m%2:ℕ))/2) := by
  have hp := blend_pos hx hy u
  have hh : 0 < (if m%2 = 1 then x else y) := by split <;> assumption
  apply log_injOn_pos (sqrt_pos.mpr (mul_pos hp hh)) (blend_pos hx hy _)
  rw [log_sqrt (mul_pos hp hh).le,log_mul hp.ne' hh.ne',log_blend hx hy,log_blend hx hy]
  rcases Nat.mod_two_eq_zero_or_one m with h|h <;> norm_num [h] <;> ring

theorem run_eq (hx : 0 < x) (hy : 0 < y) (n m : ℕ) (hm : m < 2^n) (u : ℝ) :
    run x y n m (blend x y u) = blend x y ((u+m)/2^n) := by
  induction n generalizing m u with
  | zero =>
    have he : m = 0 := by simpa using hm
    simp [run,he]
  | succ n ih =>
    rw [pow_succ] at hm
    rw [run,root_bit hx hy,ih _ (by omega)]
    congr 1
    have he : (↑(m%2:ℕ):ℝ)+2*↑(m/2:ℕ) = m := by exact_mod_cast Nat.mod_add_div m 2
    rw [pow_succ]
    field_simp
    linarith

theorem eight (hx : 0 < x) (hy : 0 < y) (m : ℕ) (hm : m < 256) :
    run x y 8 m y = Surface.weight ((m:ℝ)/256) x y := by
  simpa [blend,Surface.weight,show (2:ℝ)^8=256 by norm_num] using run_eq hx hy 8 m (by norm_num; exact hm) 0

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
