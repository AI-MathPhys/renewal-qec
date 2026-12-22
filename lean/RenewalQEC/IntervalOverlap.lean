import RenewalQEC.IntervalSlab

/-! # Sharp prefactor for the two endpoint shifts -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset

def localMin (a b c : ℝ) (r : Counts) :=
  min (mon r a b c b) (mon r b a b c)

theorem bin_sum (n : ℕ) (x y : ℝ) :
    split n (fun a b => x^a*y^b) = (x+y)^n := by
  unfold split
  rw [add_pow]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sub_slab {a b c : ℝ} (hb : 0 < b) (ha : 2*b ≤ a) (hc : 0 < c) (k j : ℕ) :
    √((k:ℝ)+1)*block k j (localMin a b c) ≤ 8*(2*√(a*b))^k*(2*√(c*b))^j := by
  unfold block split
  simp only [mul_sum]
  rw [sum_comm]
  have hsum : ∑ i ∈ range (j+1), (j.choose i:ℝ) = 2^j :=
    by exact_mod_cast Nat.sum_range_choose j
  rw [mul_pow (2:ℝ) (√(c*b)),← hsum,Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hj := Nat.le_of_lt_succ (mem_range.mp hi)
  let U := c^i*b^(j-i)
  let V := b^i*c^(j-i)
  have he : √(U*V) = (√(c*b))^j := by
    rw [← sqrt_sq (show 0 ≤ (√(c*b))^j by positivity),← pow_mul,Nat.mul_comm j 2,
      pow_mul,sq_sqrt (by positivity)]
    unfold U V
    conv_rhs => rw [mul_pow,show c^j=c^i*c^(j-i) by rw [← pow_add,Nat.add_sub_of_le hj],
      show b^j=b^i*b^(j-i) by rw [← pow_add,Nat.add_sub_of_le hj]]
    congr 1
    ring
  have ht := weighted_slab hb ha (show 0 ≤ U by unfold U; positivity)
    (show 0 ≤ V by unfold V; positivity) k
  rw [he] at ht
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (j.choose i:ℝ))).trans_eq (by ring))
  unfold split
  simp only [mul_sum]
  refine sum_le_sum fun l _ => ?_
  simp only [localMin,mon,U,V, mul_assoc]
  exact le_of_eq (by ring)

theorem inverse_count {X Y : ℝ} (hY : 0 ≤ Y) (hX : 0 < X) (h : Y ≤ X) (n : ℕ) :
    (∑ k ∈ range (n+1), (n.choose k:ℝ) * (((n:ℝ)+1)/((k:ℝ)+1)*(X^k*Y^(n-k)))) ≤
      2*(X+Y)^n := by
  have hh : (∑ k ∈ range (n+1), (n.choose k:ℝ) *
      (((n:ℝ)+1)/((k:ℝ)+1)*(X^k*Y^(n-k))))*X ≤ (X+Y)^(n+1) := by
    rw [Finset.sum_mul,add_pow X Y]
    conv_rhs => rw [sum_range_succ']
    apply le_add_of_le_of_nonneg _ (by positivity)
    refine sum_le_sum fun k hk => ?_
    have h1 : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*((k:ℝ)+1) :=
      by exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [Nat.add_sub_add_right,pow_succ X]
    apply le_of_eq
    field_simp
    linear_combination Y^(n-k) * h1
  apply le_of_mul_le_mul_right _ hX
  rw [pow_succ] at hh
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (X+Y)^n)]

theorem sqrt_ratio {n k : ℕ} (hk : k ≤ n) :
    √((n:ℝ)+1) ≤ ((n:ℝ)+1)/((k:ℝ)+1)*√((k:ℝ)+1) := by
  have hh : (k:ℝ) ≤ n := by exact_mod_cast hk
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √((k:ℝ)+1))
  rw [mul_assoc,mul_self_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_left hh 1))
    (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity))

theorem slab_total {a b c : ℝ} (hb : 0 < b) (ha : 2*b ≤ a) (hc : 0 < c) (h : c ≤ a)
    (n : ℕ) :
    √((n:ℝ)+1)*quadSum n (localMin a b c) ≤ 16*(2*√b*(√a+√c))^n := by
  let X := 2*√(a*b)
  let Y := 2*√(c*b)
  have ha' : 0 < a := by linarith
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hu : Y ≤ X := by unfold Y X; gcongr
  have he : 2*√b*(√a+√c) = X+Y := by
    unfold X Y
    rw [sqrt_mul ha'.le,sqrt_mul hc.le]
    ring
  rw [he]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (inverse_count hy.le hx hu n)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))
  unfold quadSum split
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hh : 0 ≤ block k (n-k) (localMin a b c) := by
    unfold block split localMin mon
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => mul_nonneg (by positivity) (le_min (by positivity) (by positivity)))
  have h1 := mul_le_mul_of_nonneg_right (sqrt_ratio (Nat.le_of_lt_succ (mem_range.mp hk))) hh
  rw [mul_assoc] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sub_slab hb ha hc k (n-k)) (by positivity))
  unfold X Y
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n.choose k:ℝ))]

end
end RenewalQEC.Distance.Interval
