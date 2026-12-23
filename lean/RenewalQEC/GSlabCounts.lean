import RenewalQEC.GTwo
import RenewalQEC.GSubgaussian

/-! # G.2. A count-deviation weight on one half of the sample -/
namespace RenewalQEC.Distance.SuppG.Slab
noncomputable section
open Real Finset Interval
variable {μ g : Boundary → ℝ} {r a b : ℝ} {n k d : ℕ}


def envelope (μ : Boundary → ℝ) (d : ℕ) (x : Words n) :=
  ∑ i, exp ((total (residual μ i) x)^2/(16*d))

theorem env_pos (μ : Boundary → ℝ) (d : ℕ) (x : Words n) : 0 < envelope μ d x :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem env_sum (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1) (hd : n ≤ d) :
    ∑ x : Words n, wt μ x * envelope μ d x ≤ 4*exp 1 := by
  have hh (i : Boundary) :
      ∑ x : Words n, wt μ x * exp ((total (residual μ i) x)^2/(16*d)) ≤ exp 1 := by
    by_cases h : n = 0
    · subst n
      simp [total,wt]
    have he : 0 < n := Nat.pos_of_ne_zero h
    have hm : ∑ j, μ j * residual μ i j = 0 := by
      simp [residual,mul_sub,sum_sub_distrib,← sum_mul,hn]
    have hb (j) : |residual μ i j| ≤ 1 := by
      have hi : μ i ≤ 1 := (single_le_sum (fun j _ => hp j) (mem_univ i)).trans_eq hn
      unfold residual
      split <;> rw [abs_le] <;> constructor <;> linarith [hp i]
    refine le_trans ?_ (square_moment hp hn hm hb he)
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by gcongr))) (wt_nonneg hp x)
  simp only [envelope,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun i _ => hh i).trans_eq (by simp [Boundary])

theorem env_large (hr : 0 ≤ r) (hd : 0 < d) (x : Words n)
    (h : r*√(d:ℝ)/2 ≤ fluct μ x) : exp (r^2/1024) ≤ envelope μ d x := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ
    (fun i => |total (residual μ i) x|) univ_nonempty
  have hu : r*√(d:ℝ)/2 ≤ 4*|total (residual μ i) x| :=
    h.trans ((sum_le_sum hi).trans_eq (by simp [Boundary]))
  have hs := pow_le_pow_left₀ (by positivity) hu 2
  rw [div_pow,mul_pow,sq_sqrt (by positivity),mul_pow,sq_abs] at hs
  refine le_trans ?_ (single_le_sum (f := fun j => exp ((total (residual μ j) x)^2/(16*d)))
    (fun j _ => (exp_pos _).le) (mem_univ i))
  rw [exp_le_exp,le_div_iff₀ (by positivity)]
  linarith

end
end RenewalQEC.Distance.SuppG.Slab
