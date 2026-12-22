import RenewalQEC.IntervalBinomial

/-! # Weighted slab upper bound by telescoping truncated likelihoods -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset

/-- At each step one exponential grows by at least two and the other
shrinks by at least two. The capped increasing and decreasing functions
give a summable majorant. -/
theorem telescope {X Y : ℕ → ℝ} (n : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (hp : ∀ i ≤ n, 0 ≤ X i ∧ 0 ≤ Y i ∧ X i * Y i = M^2)
    (hg : ∀ i < n, 2*X i ≤ X (i+1) ∧ 2*Y (i+1) ≤ Y i) :
    ∑ i ∈ range (n+1), min (X i) (Y i) ≤ 4*M := by
  have h : ∀ k ≤ n, (∑ i ∈ range (k+1), min (X i) (Y i)) + min (Y k) M ≤
      2*min (X k) M + 2*M := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show 0+1 = (1:ℕ) by rfl,sum_range_one]
      linarith [min_le_left (X 0) (Y 0), min_le_right (Y 0) M,
        min_le_right (X 0) (Y 0),le_min (hp 0 (Nat.zero_le n)).1 hm,
        show min (X 0) (Y 0) ≤ M from by
          by_contra! hn
          have ht := lt_min_iff.mp hn
          nlinarith [(hp 0 (Nat.zero_le n)).2.2,ht.1,ht.2]]
    | succ i ih =>
      intro hi
      have hh := ih (by omega)
      obtain ⟨hx,hy⟩ := hg i hi
      obtain ⟨h1,h2,h3⟩ := hp i (by omega)
      obtain ⟨h4,h5,h6⟩ := hp (i+1) hi
      rw [sum_range_succ]
      by_cases ha : X (i+1) ≤ M
      · rw [min_eq_left ha]
        linarith [min_le_left (X i) M,min_le_left (X (i+1)) (Y (i+1)),
          min_le_min_right M (by linarith : Y (i+1) ≤ Y i)]
      rw [min_eq_right (le_of_not_ge ha)]
      have hb : Y (i+1) ≤ M := by by_contra! h; nlinarith [lt_of_not_ge ha]
      rw [min_eq_left hb]
      by_cases hc : Y i ≤ M
      · rw [min_eq_left hc] at hh
        linarith [min_le_right (X i) M,min_le_right (X (i+1)) (Y (i+1))]
      rw [min_eq_right (le_of_not_ge hc)] at hh
      have he : X i + Y (i+1) ≤ 3*M/2 := by
        by_cases hx' : X i ≤ M/2
        · linarith
        have h0 : X i ≤ M := by by_contra! h; nlinarith [lt_of_not_ge hc]
        have hl : 2*X i*Y (i+1) ≤ M^2 := by nlinarith
        by_contra! h
        nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < X i),
          mul_nonneg (sub_nonneg.mpr h0) (show 0 ≤ 2*X i-M by linarith)]
      linarith [min_le_left (X i) M,min_le_right (X (i+1)) (Y (i+1))]
  linarith [h n le_rfl,min_le_right (X n) M,le_min (hp n le_rfl).2.1 hm]

theorem weighted_slab {a b U V : ℝ} (hb : 0 < b) (ha : 2*b ≤ a)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (n : ℕ) :
    √((n:ℝ)+1) * split n (fun i j => min (a^i*b^j*U) (b^i*a^j*V)) ≤
      8*(2*√(a*b))^n*√(U*V) := by
  let X (i : ℕ) := a^i*b^(n-i)*U
  let Y (i : ℕ) := b^i*a^(n-i)*V
  have ha' : 0 < a := by linarith
  have hp (i : ℕ) (hi : i ≤ n) :
      0 ≤ X i ∧ 0 ≤ Y i ∧ X i*Y i = ((√(a*b))^n*√(U*V))^2 := by
    unfold X Y
    refine ⟨by positivity,by positivity,?_⟩
    rw [mul_pow,← pow_mul, Nat.mul_comm n 2,pow_mul,sq_sqrt (by positivity),
      sq_sqrt (by positivity),mul_pow]
    conv_rhs => rw [show a^n = a^i*a^(n-i) by rw [← pow_add,Nat.add_sub_of_le hi],
      show b^n = b^i*b^(n-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
    ring
  have hg (i : ℕ) (hi : i < n) : 2*X i ≤ X (i+1) ∧ 2*Y (i+1) ≤ Y i := by
    unfold X Y
    rw [show n-i=n-(i+1)+1 by omega,pow_succ b (n-_),pow_succ a (n-_),
      pow_succ a i,pow_succ b i]
    constructor
    · linarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ a^i*b^(n-(i+1))*U)]
    · linarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ b^i*a^(n-(i+1))*V)]
  unfold split
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (n+1), (2*2^n)*min (X i) (Y i) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_assoc]
      have ht := hp i (Nat.le_of_lt_succ (mem_range.mp hi))
      exact mul_le_mul_of_nonneg_right (choose_cap n i) (le_min ht.1 ht.2.1)
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_pow]
      linarith [mul_le_mul_of_nonneg_left (telescope n (by positivity) hp hg)
        (by positivity : (0:ℝ) ≤ 2^n)]

end
end RenewalQEC.Distance.Interval
