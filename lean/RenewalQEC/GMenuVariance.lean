import RenewalQEC.GMenuTilt

/-! # G.5. Independent non-identically distributed scores and their variances -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset
variable {I : Type} [Fintype I] [DecidableEq I]
  {X : I → Type} [∀ i, Fintype (X i)] {μ f : ∀ i, X i → ℝ}

theorem diagonal (hn : ∀ i, ∑ x, μ i x = 1) (f : ∀ i, X i → ℝ) (i : I) :
    ∑ z, product μ z*f i (z i) = ∑ x, μ i x*f i x := by
  let g (j : I) (x : X j) := μ j x*(if i = j then f j x else 1)
  have he (z : ∀ i, X i) : product μ z*f i (z i) = product g z := by
    simp only [product,g,prod_mul_distrib,prod_ite_eq,mem_univ,if_true]
  simp only [he,product_total]
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp [g]
  · intro j _ hj
    simp [g,Ne.symm hj,hn]

theorem off_diagonal (hz : ∀ i, ∑ x, μ i x*f i x = 0) (i j : I) (h : j ≠ i) :
    ∑ z, product μ z*(f i (z i)*f j (z j)) = 0 := by
  let g (k : I) (x : X k) := μ k x*((if i = k then f k x else 1)*(if j = k then f k x else 1))
  have he (z : ∀ i, X i) : product μ z*(f i (z i)*f j (z j)) = product g z := by
    simp only [product,g,prod_mul_distrib,prod_ite_eq,mem_univ,if_true]
  simp only [he,product_total]
  apply prod_eq_zero (mem_univ i)
  simp [g,h,hz]

theorem independent_squares (hn : ∀ i, ∑ x, μ i x = 1) (hz : ∀ i, ∑ x, μ i x*f i x = 0) :
    ∑ z, product μ z*(∑ i, f i (z i))^2 = ∑ i, ∑ x, μ i x*(f i x)^2 := by
  simp only [sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single_of_mem i (mem_univ _)]
  · exact diagonal hn (fun j x => f j x*f j x) i
  · exact fun j _ hj => off_diagonal hz i j hj

def mean {Y : Type} [Fintype Y] (u s : Y → ℝ) := ∑ x, u x*s x
def spread {Y : Type} [Fintype Y] (u s : Y → ℝ) := ∑ x, u x*(s x-mean u s)^2

theorem variance_total (hn : ∀ i, ∑ x, μ i x = 1) (f : ∀ i, X i → ℝ) (c : ℝ) :
    ∑ z, product μ z*((c+∑ i, f i (z i))-(c+∑ i, mean (μ i) (f i)))^2 =
      ∑ i, spread (μ i) (f i) := by
  let g (i) (x : X i) := f i x-mean (μ i) (f i)
  have hz (i) : ∑ x, μ i x*g i x = 0 := by
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul,mean,sub_self]
  refine Eq.trans ?_ (independent_squares (f := g) hn hz)
  refine sum_congr rfl fun z _ => ?_
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]

theorem popoviciu {Y : Type} [Fintype Y] {u s : Y → ℝ} {l r : ℝ}
    (hu : ∀ x, 0 ≤ u x) (hn : ∑ x, u x = 1)
    (hb : ∀ x, 0 < u x → s x ∈ Set.Icc l r) :
    spread u s ≤ (r-l)^2/4 := by
  let m := mean u s
  have h (x) : u x*(s x-m)^2 ≤ (l+r-2*m)*(u x*s x)+(m^2-l*r)*u x := by
    rcases (hu x).eq_or_lt with hx|hx
    · simp [← hx]
    have hi := hb x hx
    linarith only [mul_nonneg hx.le (mul_nonneg (sub_nonneg.mpr hi.1) (sub_nonneg.mpr hi.2))]
  have he := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib,← mul_sum,← mul_sum,hn] at he
  change spread u s ≤ (l+r-2*m)*m+(m^2-l*r)*1 at he
  linarith [sq_nonneg (l+r-2*m)]

end
end RenewalQEC.Distance.Surface.Match
