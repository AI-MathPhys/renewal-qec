import RenewalQEC.GSlabHalf
import RenewalQEC.GSlabPoint

/-! # G.2. Joint Gaussian tail and inverse square-root interval probability -/
namespace RenewalQEC.Distance.SuppG.Slab
noncomputable section
open Real Finset Interval
variable {μ g : Boundary → ℝ} {r a b : ℝ} {n k d : ℕ}

open scoped Classical in
def mass (μ g : Boundary → ℝ) (b r : ℝ) (d : ℕ) :=
  ∑ z : Words d, if event μ g b r z then wt μ z else 0

theorem two_halves (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hg : ∀ i, 0 < g i) (hs : Concentrated μ g a 1) (ha : 0 < a)
    (hr : 0 ≤ r) (b : ℝ) (h1 : n ≤ k+1) (h2 : k ≤ n+1) (hd : 0 < n+k) :
    √((n+k:ℕ):ℝ) * (a * (mass μ g b r (n+k)*exp (r^2/1024))) ≤
      exp 1*(64*exp 1) := by
  let u := exp (-(b/2))
  have hu : 0 < u := exp_pos _
  have hl := half_env hp hn hg hs ha hu h1 (rfl : n+k=n+k)
  have hh := half_env hp hn hg hs ha hu h2 (Nat.add_comm k n)
  rw [sum_comm] at hh
  have h := add_le_add hl hh
  rw [← mul_add,← mul_add,← sum_add_distrib] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans_eq (by ring : _ = 64*exp 1)) (exp_pos _).le)
  rw [mul_left_comm (exp 1),mul_left_comm (exp 1) a]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha.le) (sqrt_nonneg _)
  rw [mass,← (join n k).sum_comp,Fintype.sum_prod_type,sum_mul,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_mul,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_comm (wt μ y),mul_comm (wt g y),← mul_add]
  split
  · exact pointwise hp hg hr hd x y (by assumption)
  · rw [zero_mul]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (wt_nonneg hp x)
      (wt_nonneg hp y)) (kernel_nn (mul_pos hu (mul_pos (wt_pos hg x) (wt_pos hg y)))))
        (add_nonneg (env_pos _ _ _).le (env_pos _ _ _).le))

theorem gaussian (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hg : ∀ i, 0 < g i) (hs : Concentrated μ g a 1) (ha : 0 < a)
    (hr : 0 ≤ r) (b : ℝ) (hd : 0 < d) :
    mass μ g b r d ≤ (64*exp 2/a)/√(d:ℝ) * exp (-(r^2/1024)) := by
  have h := two_halves (n := d/2) (k := d-d/2) hp hn hg hs ha hr b (by omega)
    (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : d/2 ≤ d)] at h
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),le_div_iff₀ (by positivity),
    le_div_iff₀ ha,show exp 2 = exp 1*exp 1 by rw [← exp_add]; norm_num]
  linarith only [h]

end
end RenewalQEC.Distance.SuppG.Slab
