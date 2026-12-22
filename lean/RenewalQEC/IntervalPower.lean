import RenewalQEC.IntervalSlope
import Mathlib.Data.Nat.Choose.Central

/-! # Polynomial factors at the crossover, without a normal approximation -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real
variable {m : ℕ} {p : ℝ}

theorem binomial (m : ℕ) :
    (4:ℝ)^m ≤ √(4*(m:ℝ)+1)*m.centralBinom := by
  induction m with
  | zero => simp
  | succ n ih =>
    have h : ((n:ℝ)+1)*(n+1).centralBinom =
        2*(2*(n:ℝ)+1)*n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hu : 4*((n:ℝ)+1)*√(4*n+1) ≤ 2*(2*(n:ℝ)+1)*√(4*((n:ℝ)+1)+1) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
        mul_pow,mul_pow (2*_) (√_),sq_sqrt (by positivity),sq_sqrt (by positivity)]
      linarith
    push_cast
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    linarith [mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ n.centralBinom by positivity),
      congrArg (fun a => a * √(4*((n:ℝ)+1)+1)) h]

theorem central_sharp (m : ℕ) : (4:ℝ)^m ≤ 2*√((m:ℝ)+1)*Nrows m := by
  have hr : (m.centralBinom : ℝ) ≤ Nrows m := by
    unfold Nrows
    rw [Nat.choose_succ_succ']
    unfold Nat.centralBinom
    exact_mod_cast Nat.le_add_right _ _
  refine (binomial m).trans (mul_le_mul ?_ hr (by positivity) (by positivity))
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
    mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith

theorem oracle_scale {a : ℝ} (hp : 0 < p) (ha : 0 < a) (m : ℕ) :
    p * (2*√(p*a))^(2*m) ≤ 2*√((m:ℝ)+1)*topTerm m p a := by
  rw [pow_mul,mul_pow,sq_sqrt (by positivity),mul_pow,mul_pow,topTerm]
  convert mul_le_mul_of_nonneg_right (central_sharp m) (by positivity : 0 ≤ p^(m+1)*a^m)
    using 1 <;> ring

theorem bernstein {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (n : ℕ) :
    x^(n+1) + ((n:ℝ)+1)*t*x^n ≤ (x+t)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ (x+t)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ x+t))
    simp only [pow_succ x]
    linarith [show 0 ≤ ((n:ℝ)+1)*t^2*x^n by positivity]

theorem power_diff {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (n : ℕ) :
    x^(n+1)-y^(n+1) ≤ ((n:ℝ)+1)*(x-y)*x^n := by
  have hx := hy.trans h
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h (n+1)) (sub_nonneg.mpr h)
    have hh := mul_le_mul_of_nonneg_left ih hx
    simp only [pow_succ x,pow_succ y] at hh hl ⊢
    linarith

theorem power_slack {x y I s t C : ℝ} (hy : 0 ≤ y) (h : y ≤ x)
    (hs : 0 < s) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hl : x + s*t = I) (hg : x-y ≤ C*t^2) (m : ℕ) :
    ((m:ℝ)+1)*s^2*(x^(2*m+1)-y^(2*m+1)) ≤ 2*C*I^2*I^(2*m) := by
  have hx := hy.trans h
  have hb : ((m:ℝ)+1)*(s*t)*x^m ≤ I^(m+1) :=
    (le_add_of_nonneg_left (pow_nonneg hx (m+1))).trans
      ((bernstein hx (mul_nonneg hs.le ht) m).trans_eq (by rw [hl]))
  have hh := pow_le_pow_left₀ (by positivity) hb 2
  have hu := power_diff hy h (2*m)
  push_cast at hu
  calc
    _ ≤ ((m:ℝ)+1)*s^2*((2*((m:ℝ)+1))*(C*t^2)*x^(2*m)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hu.trans ?_
      have hd : 0 ≤ x-y := sub_nonneg.mpr h
      gcongr
      linarith
    _ = 2*C*(((m:ℝ)+1)*(s*t)*x^m)^2 := by rw [pow_mul]; ring
    _ ≤ 2*C*(I^(m+1))^2 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [pow_mul]; ring

end
end RenewalQEC.Distance.Interval
