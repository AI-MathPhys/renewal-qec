import RenewalQEC.MethodsPrice

/-! # Supplement G.1. Exact two-law minimax dual over the unit interval -/
namespace RenewalQEC.Methods.Rate
noncomputable section
open Distance AuditF
variable {Y : Type*} [Fintype Y] {A B : Table Y}

/-- Each term is the smaller weighted cost on a strict disagreement. -/
def conflictValue (A B : Table Y) (u : ℝ) :=
  ∑ y ∈ conflicts A B, min (u*gap A y) ((1-u)*gap B y)

theorem conflict_le (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    {u : ℝ} (_hu : u ∈ Set.Icc (0:ℝ) 1) : conflictValue A B u ≤ minimax A B := by
  by_cases hn : (conflicts A B).Nonempty
  · obtain ⟨k,t,ht,he⟩ := sorted_exists ha hb hn
    have hh := ht.balance
    rw [zero_add,zero_add] at hh
    calc
      _ ≤ u*left (conflicts A B) (gap A) t + (1-u)*right (conflicts A B) (gap B) t := by
        unfold conflictValue left right
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y hy => ?_
        have h1 := mul_le_mul_of_nonneg_right (min_le_left (u*gap A y) ((1-u)*gap B y))
          (ht.prob y hy).1
        have h2 := mul_le_mul_of_nonneg_right (min_le_right (u*gap A y) ((1-u)*gap B y))
          (sub_nonneg.mpr (ht.prob y hy).2)
        linarith
      _ = _ := by rw [he,← hh]; ring
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [conflictValue,he,no_conflict ha he]

/-- The maximum is achieved, also for empty conflict sets and ties. -/
theorem conflict_dual (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B) :
    IsGreatest (conflictValue A B '' Set.Icc (0:ℝ) 1) (minimax A B) := by
  refine ⟨?_,?_⟩
  · by_cases hn : (conflicts A B).Nonempty
    · obtain ⟨k,t,ht,he⟩ := sorted_exists ha hb hn
      obtain ⟨h1,h2⟩ := gap_pos ha hb k ht.mem
      have hs := add_pos h2 h1
      refine ⟨gap B k/(gap B k+gap A k),⟨div_nonneg h2.le hs.le,
        (div_le_one hs).mpr (by linarith)⟩,?_⟩
      rw [he,← price_hit (gap_pos ha hb) ht,price,Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hx : 1-gap B k/(gap B k+gap A k) = gap A k/(gap B k+gap A k) := by
        field_simp; ring
      rw [hx,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_mul_inv,div_eq_mul_inv,
        div_eq_mul_inv,min_mul_of_nonneg _ _ (inv_nonneg.mpr hs.le)]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [conflictValue,he,no_conflict ha he]⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact conflict_le ha hb hu

theorem half_conflict (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B) :
    (∑ y ∈ conflicts A B, min (gap A y) (gap B y))/2 ≤ minimax A B := by
  refine le_trans ?_ (conflict_le ha hb (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num))
  rw [div_eq_inv_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [show (1:ℝ)-1/2=1/2 by norm_num,one_div,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2⁻¹)]

end
end RenewalQEC.Methods.Rate
