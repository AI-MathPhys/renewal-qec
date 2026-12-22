import RenewalQEC.IntervalOverlap

/-! # A uniform small-ball estimate from two atoms of the tilted law

Peel off a fair two-point component of mass 2r at each site. Conditional on
the number of such sites, the likelihood ratio grows geometrically along a
binomial row. All other sites may shift this row by an arbitrary factor. -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset

def kernel (z : ℝ) := min z (1/z)
def coin (x y : ℝ) (k : ℕ) (u : ℝ) :=
  split k fun i j => kernel (u*x^i*y^j)

theorem coin_step (x y : ℝ) (k : ℕ) (u : ℝ) :
    coin x y (k+1) u = coin x y k (u*y) + coin x y k (u*x) := by
  unfold coin
  rw [split_step]
  congr 2 <;> funext i j <;> congr 1 <;> ring

theorem coin_cap {u x y : ℝ} (hu : 0 < u) (hy : 0 < y) (hx : 2*y ≤ x) (k : ℕ) :
    √((k:ℝ)+1) * coin x y k u ≤ 8*2^k := by
  have hp : 0 < x := by linarith
  let X (i : ℕ) := u*x^i*y^(k-i)
  let Y (i : ℕ) := 1/X i
  have hX (i) : 0 < X i := by unfold X; positivity
  have hh (i : ℕ) (_ : i ≤ k) : 0 ≤ X i ∧ 0 ≤ Y i ∧ X i * Y i = 1^2 := by
    refine ⟨(hX i).le,div_nonneg zero_le_one (hX i).le,?_⟩
    unfold Y
    rw [mul_one_div,div_self (hX i).ne',one_pow]
  have hg (i : ℕ) (hi : i < k) : 2*X i ≤ X (i+1) ∧ 2*Y (i+1) ≤ Y i := by
    have h : 2*X i ≤ X (i+1) := by
      unfold X
      rw [show k-i=k-(i+1)+1 by omega,pow_succ y,pow_succ x]
      linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ u*x^i*y^(k-(i+1)))]
    refine ⟨h,?_⟩
    unfold Y
    rw [← mul_div_assoc,div_le_div_iff₀ (hX _) (hX _)]
    linarith
  unfold coin split kernel
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range (k+1), (2*2^k)*min (X i) (Y i) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (choose_cap k i)
        (le_min (hX i).le (div_nonneg zero_le_one (hX i).le))
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (telescope k zero_le_one hh hg)
        (by positivity : (0:ℝ) ≤ 2^k)]

def envelope (X Y : ℝ) (n k : ℕ) :=
  split n fun i j => X^i*Y^j/√((k:ℝ)+i+1)

theorem envelope_step (X Y : ℝ) (n k : ℕ) :
    envelope X Y (n+1) k = Y*envelope X Y n k + X*envelope X Y n (k+1) := by
  unfold envelope
  rw [split_step]
  unfold split
  rw [mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun i h => ?_
    ring_nf
  · refine sum_congr rfl fun i h => ?_
    push_cast
    ring_nf

theorem envelope_cap {X Y : ℝ} (hx : 0 < X) (hy : 0 ≤ Y) (n : ℕ) :
    X * (√((n:ℝ)+1) * envelope X Y n 0) ≤ (X+Y)^(n+1) := by
  unfold envelope split
  rw [mul_sum,mul_sum,add_pow X Y]
  conv_rhs => rw [sum_range_succ']
  apply le_add_of_le_of_nonneg _ (by positivity)
  refine sum_le_sum fun k hk => ?_
  have h1 : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*((k:ℝ)+1) :=
    by exact_mod_cast Nat.add_one_mul_choose_eq n k
  simp only [Nat.add_sub_add_right,pow_succ X,Nat.cast_zero,zero_add]
  have hs := sqrt_ratio (Nat.le_of_lt_succ (mem_range.mp hk))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ (n.choose k:ℝ)*(X^k*Y^(n-k)/√((k:ℝ)+1)))) hx.le).trans ?_
  apply le_of_eq
  field_simp
  linear_combination Y^(n-k) * h1

end
end RenewalQEC.Distance.Interval
