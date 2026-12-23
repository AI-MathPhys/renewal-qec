import RenewalQEC.GShannon

/-! # G.1. Equality of the two designated scores and the symmetric bound -/
namespace RenewalQEC.Distance.SuppG.Entropy
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {μ A C F : X → ℝ} {t : ℝ}


omit [Fintype X] in
theorem log_mix (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i) (t : ℝ) (i : X) :
    log (mix A C t i) = t*log (A i)+(1-t)*log (C i) := by
  change log (A i ^ t * C i ^ (1-t)) = _
  rw [log_mul (rpow_pos_of_pos (ha i) _).ne' (rpow_pos_of_pos (hc i) _).ne',
    log_rpow (ha i),log_rpow (hc i)]

theorem affine (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i) (μ : X → ℝ) (t : ℝ) :
    value μ (mix A C t) = t*value μ A+(1-t)*value μ C := by
  simp only [value,log_mix ha hc,mul_add,sum_add_distrib,mul_left_comm (μ _) t,
    mul_left_comm (μ _) (1-t),← mul_sum]
  ring

theorem optimal (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hm : ∀ u ∈ Set.Icc (0:ℝ) 1, moment A C t ≤ moment A C u)
    (hb : 0 < moment A C t) :
    let ν := normal (mix A C t)
    J ν A = moment A C t ∧ J ν C = moment A C t := by
  intro ν
  have hs : ∑ i, ν i*(log (A i)-log (C i)) = 0 := stationary ha hc ht hm
  simp only [mul_sub,sum_sub_distrib] at hs
  have he : value ν A = value ν C := by unfold value; linarith
  have hh : J ν (mix A C t) = moment A C t := by
    obtain ⟨hp,hn⟩ := normalized (mix_pos ha hc t) hb
    exact (entropy_bound hp hn (mix_pos ha hc t) hb).2.mpr rfl
  have hq : value ν (mix A C t) = value ν C := by rw [affine ha hc,he]; ring
  rw [J,hq] at hh
  exact ⟨by rw [J,he,hh],hh⟩

theorem half_J (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i) (μ : X → ℝ) :
    √(J μ A*J μ C) = J μ (mix A C (1/2)) := by
  rw [J,J,J,← exp_add,sqrt_eq_rpow,← exp_mul,affine ha hc]
  congr 1
  ring

theorem symmetric (hp : ∀ i, 0 < μ i) (hn : ∑ i, μ i = 1)
    (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i) (h : 0 < moment A C (1/2)) :
    √(J μ A*J μ C) ≤ moment A C (1/2) ∧
      (√(J μ A*J μ C) = moment A C (1/2) ↔ μ = normal (mix A C (1/2))) := by
  rw [half_J ha hc]
  exact entropy_bound hp hn (mix_pos ha hc _) h

end
end RenewalQEC.Distance.SuppG.Entropy
