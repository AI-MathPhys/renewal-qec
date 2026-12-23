import RenewalQEC.GStrict

/-! # G.1. The entropy functional and its strict equality case -/
namespace RenewalQEC.Distance.SuppG.Entropy
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {μ A C F : X → ℝ} {t : ℝ}


def shannon (μ : X → ℝ) := -∑ i, μ i*log (μ i)
def value (μ F : X → ℝ) := shannon μ + ∑ i, μ i*log (F i)
def J (μ F : X → ℝ) := exp (value μ F)
def normal (F : X → ℝ) := fun i => F i / ∑ j, F j

theorem value_eq (μ F : X → ℝ) :
    value μ F = ∑ i, μ i*(log (F i)-log (μ i)) := by
  simp only [value,shannon,mul_sub,sum_sub_distrib]; ring

theorem normalized (hf : ∀ i, 0 < F i) (h : 0 < ∑ i, F i) :
    (∀ i, 0 < normal F i) ∧ ∑ i, normal F i = 1 := by
  refine ⟨fun i => div_pos (hf i) h,?_⟩
  unfold normal
  rw [← sum_div,div_self h.ne']

theorem normalized_value (hn : ∑ i, μ i = 1) (hf : ∀ i, 0 < F i) (h : 0 < ∑ i, F i) :
    value μ (normal F) = value μ F - log (∑ i, F i) := by
  simp only [value,normal,log_div (hf _).ne' h.ne',mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul]
  ring

theorem strict (hp : ∀ i, 0 < μ i) (hn : ∑ i, μ i = 1)
    (hf : ∀ i, 0 < F i) (ho : ∑ i, F i = 1) (hne : μ ≠ F) :
    value μ F < 0 := by
  have he (i) : μ i * (log (F i)-log (μ i)) ≤ F i-μ i := by
    rw [← log_div (hf i).ne' (hp i).ne']
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hf i) (hp i))) (hp i).le
    rwa [mul_sub,mul_div_cancel₀ _ (hp i).ne',mul_one] at h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rw [value_eq]
  refine lt_of_lt_of_eq (sum_lt_sum (s := univ) (fun i _ => he i) ⟨i,mem_univ _,?_⟩) ?_
  · rw [← log_div (hf i).ne' (hp i).ne']
    have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos (hf i) (hp i))
      (fun h => hi ((div_eq_one_iff_eq (hp i).ne').mp h).symm)) (hp i)
    rwa [mul_sub,mul_div_cancel₀ _ (hp i).ne',mul_one] at h
  · rw [sum_sub_distrib,hn,ho,sub_self]

theorem entropy_bound (hp : ∀ i, 0 < μ i) (hn : ∑ i, μ i = 1)
    (hf : ∀ i, 0 < F i) (h : 0 < ∑ i, F i) :
    J μ F ≤ ∑ i, F i ∧ (J μ F = ∑ i, F i ↔ μ = normal F) := by
  obtain ⟨hm,ho⟩ := normalized hf h
  have he := normalized_value hn hf h
  by_cases hh : μ = normal F
  · have h0 : value μ (normal F) = 0 := by rw [← hh,value_eq]; simp
    have hj : J μ F = ∑ i, F i := by
      rw [J,show value μ F = log (∑ i, F i) by linarith,exp_log h]
    exact ⟨hj.le,iff_of_true hj hh⟩
  have hs : J μ F < ∑ i, F i := (lt_log_iff_exp_lt h).mp (by linarith [strict hp hn hm ho hh])
  exact ⟨hs.le,iff_of_false hs.ne hh⟩

end
end RenewalQEC.Distance.SuppG.Entropy
