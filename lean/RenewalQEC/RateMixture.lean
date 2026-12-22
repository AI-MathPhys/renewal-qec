import RenewalQEC.RateCoin

/-! # Uniform concentration of tilted products with an arbitrary offset -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset

abbrev Words (n : ℕ) := Fin n → Boundary
def wt {n : ℕ} (f : Boundary → ℝ) (z : Words n) := ∏ i, f (z i)

theorem wt_cons {n : ℕ} (f : Boundary → ℝ) (x : Boundary) (z : Words n) :
    wt f (Fin.cons x z) = f x * wt f z := by
  simp [wt,Fin.prod_univ_succ]

theorem wt_sum (n : ℕ) (f : Boundary → ℝ) : (∑ z : Words n, wt f z) = (∑ x, f x)^n := by
  unfold wt
  rw [← Fintype.prod_sum (fun _ : Fin n => f)]
  simp

/-- Subtract equal mass from two distinguished atoms. -/
theorem peel {f g : Boundary → ℝ} {a b : Boundary} {r c : ℝ} (hab : a ≠ b)
    (hf : ∀ i, 0 ≤ f i) (ha : r ≤ f a) (hb : r ≤ f b) (hg : ∀ i, g i ≤ c) :
    ∑ i, f i*g i ≤ ((∑ i, f i)-2*r)*c + r*(g b + g a) := by
  let d (i : Boundary) := f i - (if i = a then r else 0) - (if i = b then r else 0)
  have hd (i : Boundary) : 0 ≤ d i := by
    by_cases h : i = a
    · simp [d,h,hab,ha]
    by_cases h' : i = b
    · simp [d,h',Ne.symm hab,hb]
    simp [d,h,h',hf]
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hg i) (hd i)
  simp only [d,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    ← sum_mul] at h
  linarith

theorem mixture {f g : Boundary → ℝ} {a b : Boundary} {r : ℝ}
    (hab : a ≠ b) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 < g i)
    (ha : r ≤ f a) (hb : r ≤ f b) (hr : 0 < r) (hs : 2*g b ≤ g a)
    (n k : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ z : Words n, wt f z * coin (g a) (g b) k (u*wt g z)) ≤
      8*2^k * envelope (2*r) ((∑ i, f i)-2*r) n k := by
  induction n generalizing k u with
  | zero =>
    simp [wt,envelope,split]
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact coin_cap hu (hg b) hs k
  | succ n ih =>
    let F (i : Boundary) := ∑ z : Words n, wt f z * coin (g a) (g b) k (u*g i*wt g z)
    let Y := (∑ i, f i)-2*r
    have H (i : Boundary) : F i ≤ 8*2^k * envelope (2*r) Y n k := ih k (mul_pos hu (hg i))
    have hj : F b + F a ≤ 8*2^(k+1) * envelope (2*r) Y n (k+1) := by
      refine le_trans ?_ (ih (k+1) hu)
      unfold F
      rw [← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [coin_step, mul_add, mul_right_comm u (g b),mul_right_comm u (g a)]
    rw [← (Fin.consEquiv (n := n) (fun _ => Boundary)).sum_comp,Fintype.sum_prod_type]
    change (∑ i, ∑ z : Words n, wt f (Fin.cons i z) *
      coin (g a) (g b) k (u*wt g (Fin.cons i z))) ≤ _
    simp only [wt_cons,← mul_assoc]
    have he : (∑ i, ∑ z : Words n, f i*wt f z*coin (g a) (g b) k (u*g i*wt g z)) =
        ∑ i, f i*F i := by
      unfold F
      simp only [mul_sum,mul_assoc]
    rw [he,envelope_step]
    refine (peel hab hf ha hb H).trans ?_
    have ht := mul_le_mul_of_nonneg_left hj hr.le
    unfold Y at *
    rw [pow_succ] at ht
    linarith only [ht]

theorem small_ball {f g : Boundary → ℝ} {a b : Boundary} {r : ℝ}
    (hab : a ≠ b) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 < g i)
    (ha : r ≤ f a) (hb : r ≤ f b) (hr : 0 < r) (hs : 2*g b ≤ g a)
    (n : ℕ) {u : ℝ} (hu : 0 < u) :
    r * (√((n:ℝ)+1) * ∑ z : Words n, wt f z * kernel (u*wt g z)) ≤
      4*(∑ i, f i)^(n+1) := by
  have hh := mixture hab hf hg ha hb hr hs n 0 hu
  simp only [coin,split,zero_add,range_one,sum_singleton,Nat.choose_zero_right,Nat.cast_one,
    tsub_zero,pow_zero,mul_one,one_mul] at hh
  have ht := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ ({a,b} : Finset Boundary))
    (fun i _ _ => hf i)
  rw [sum_pair hab] at ht
  have he := envelope_cap (by positivity : 0 < 2*r) (by linarith : 0 ≤ (∑ i, f i)-2*r) n
  rw [add_sub_cancel] at he
  linarith only [he,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ r * √((n:ℝ)+1))]

end
end RenewalQEC.Distance.Interval
