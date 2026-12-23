import RenewalQEC.GSlabCounts

/-! # G.2. Conditioning on a half sample and summing the tilted kernel -/
namespace RenewalQEC.Distance.SuppG.Slab
noncomputable section
open Real Finset Interval
variable {μ g : Boundary → ℝ} {r a b : ℝ} {n k d : ℕ}


theorem half_env (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hg : ∀ i, 0 < g i) (hs : Concentrated μ g a 1) (ha : 0 < a)
    {u : ℝ} (hu : 0 < u) (hk : n ≤ k+1) (hd : n+k = d) :
    √(d:ℝ) * (a * ∑ x : Words n, ∑ y : Words k, wt μ x * wt μ y *
      kernel (u*(wt g x*wt g y)) * envelope μ d x) ≤ 32*exp 1 := by
  have he : √(d:ℝ) ≤ 2*√((k:ℝ)+1) := by
    have h1 : (n:ℝ) ≤ k+1 := by exact_mod_cast hk
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
      mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),← hd,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : √((k:ℝ)+1) * (a * ∑ x : Words n, ∑ y : Words k, wt μ x * wt μ y *
      kernel (u*(wt g x*wt g y)) * envelope μ d x) ≤ 4 * ∑ x : Words n, wt μ x * envelope μ d x := by
    simp only [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h := hs (mul_pos hu (wt_pos hg x)) k
    rw [one_pow,mul_one] at h
    have hv := mul_le_mul_of_nonneg_left h (mul_nonneg (wt_nonneg hp x) (env_pos μ d x).le)
    apply le_trans _ (hv.trans_eq (by ring))
    simp only [mul_sum]
    exact le_of_eq (sum_congr rfl fun y _ => by rw [mul_assoc u]; ring)
  have h3 := env_sum (n := n) (d := d) hp hn (by omega)
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg ha.le (sum_nonneg fun x _ =>
      sum_nonneg fun y _ => mul_nonneg (mul_nonneg (mul_nonneg (wt_nonneg hp x)
        (wt_nonneg hp y)) (kernel_nn (mul_pos hu (mul_pos (wt_pos hg x) (wt_pos hg y)))))
          (env_pos μ d x).le))).trans ?_
  linarith only [h2,h3]

end
end RenewalQEC.Distance.SuppG.Slab
