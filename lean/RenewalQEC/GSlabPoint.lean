import RenewalQEC.GSlabCounts

/-! # G.2. Converting a translated score interval into a kernel lower bound -/
namespace RenewalQEC.Distance.SuppG.Slab
noncomputable section
open Real Finset Interval
variable {μ g : Boundary → ℝ} {r a b : ℝ} {n k d : ℕ}

def event (μ g : Boundary → ℝ) (b r : ℝ) (x : Words d) :=
  2*log (wt g x) ∈ Set.Icc b (b+1) ∧ r < fluct μ x/√(d:ℝ)

theorem unit_interval {z : ℝ} (hz : 0 < z)
    (h : 2*log z ∈ Set.Icc b (b+1)) : 1 ≤ exp 1*kernel (exp (-(b/2))*z) := by
  rw [kernel,mul_min_of_nonneg _ _ (exp_pos _).le]
  refine le_min ?_ ?_
  · rw [← mul_assoc,← exp_add,← exp_log hz,← exp_add]
    exact one_le_exp (by linarith [h.1])
  · rw [← mul_div_assoc,mul_one,one_le_div (by positivity),← exp_log hz,← exp_add]
    exact exp_le_exp.mpr (by linarith [h.2])

theorem pointwise (hp : ∀ i, 0 ≤ μ i) (hg : ∀ i, 0 < g i) (hr : 0 ≤ r)
    (hd : 0 < n+k) (x : Words n) (y : Words k) (h : event μ g b r (join n k (x,y))) :
    wt μ (join n k (x,y))*exp (r^2/1024) ≤
      exp 1 * (wt μ x * wt μ y * kernel (exp (-(b/2))*(wt g x*wt g y)) *
        (envelope μ (n+k) x + envelope μ (n+k) y)) := by
  have hu := unit_interval (wt_pos hg _) h.1
  have ht := (lt_div_iff₀ (by positivity : 0 < √((n+k:ℕ):ℝ))).mp h.2
  have hs := fluct_join μ x y
  have hl : exp (r^2/1024) ≤ envelope μ (n+k) x + envelope μ (n+k) y := by
    rcases le_total (fluct μ x) (fluct μ y) with hxy|hxy
    · exact (env_large hr hd y (by linarith)).trans (le_add_of_nonneg_left (env_pos _ _ _).le)
    · exact (env_large hr hd x (by linarith)).trans (le_add_of_nonneg_right (env_pos _ _ _).le)
  rw [wt_join] at hu ⊢
  have hh := mul_le_mul hu hl (exp_pos _).le (zero_le_one.trans hu)
  rw [one_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (wt_nonneg hp x)
    (wt_nonneg hp y))).trans_eq (by ring)

end
end RenewalQEC.Distance.SuppG.Slab
