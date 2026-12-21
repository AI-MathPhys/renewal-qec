import RenewalQEC.MethodsTradeoff

/-! # Finite dual price formula for two-law randomized minimax recovery

The support of the maximum reduces to the slopes of the disagreement
records. No optimization variables remain in the value formula.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Rate

open Distance AuditF

variable {Y : Type*} {s : Finset Y} {a b t : Y → ℝ} {k : Y}

def price (s : Finset Y) (a b : Y → ℝ) (k : Y) :=
  (∑ i ∈ s, min (b k * a i) (a k * b i)) / (b k + a k)

theorem price_le (h : ∀ i ∈ s, 0 < a i ∧ 0 < b i) (hk : k ∈ s)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1) :
    price s a b k ≤ max (left s a t) (right s b t) := by
  obtain ⟨ha,hb⟩ := h k hk
  apply (div_le_iff₀ (add_pos hb ha)).mpr
  calc
    _ ≤ b k * left s a t + a k * right s b t := by
      unfold left right
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left (b k*a i) (a k*b i)) (ht i hi).1
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right (b k*a i) (a k*b i))
        (sub_nonneg.mpr (ht i hi).2)
      linarith
    _ ≤ _ := by
      rw [mul_comm (max _ _),add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le)

theorem price_hit (h : ∀ i ∈ s, 0 < a i ∧ 0 < b i) (ht : Plan s a b 0 0 k t) :
    price s a b k = left s a t := by
  obtain ⟨ha,hb⟩ := h k ht.mem
  rw [price,div_eq_iff (add_pos hb ha).ne']
  calc
    _ = b k * left s a t + a k * right s b t := by
      unfold left right
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (h i hi).1
      rcases lt_trichotomy (b k/a k) (b i/a i) with hl|he|hr
      · rw [ht.first i hi hl,min_eq_left (by linarith [(div_lt_div_iff₀ ha hi').mp hl])]
        ring
      · have he' := (div_eq_div_iff ha.ne' hi'.ne').mp he
        rw [min_eq_left (by linarith)]
        linarith [congrArg (· * t i) he']
      · rw [ht.last i hi hr,min_eq_right (by linarith [(div_lt_div_iff₀ hi' ha).mp hr])]
        ring
    _ = _ := by
      have hb' := ht.balance
      rw [zero_add,zero_add] at hb'
      rw [← hb']; ring

variable [Fintype Y]

theorem dual_price {A B : Table Y} (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    (hn : (conflicts A B).Nonempty) :
    minimax A B = (conflicts A B).sup' hn (price (conflicts A B) (gap A) (gap B)) := by
  obtain ⟨k,t,ht,he⟩ := sorted_exists ha hb hn
  have h := gap_pos ha hb
  rw [he]
  apply le_antisymm
  · exact le_trans (price_hit h ht).ge (Finset.le_sup' _ ht.mem)
  · apply Finset.sup'_le
    intro i hi
    have eq := ht.balance
    rw [zero_add,zero_add] at eq
    exact (price_le h hi ht.prob).trans (max_le le_rfl eq.ge)

end Rate
end
end RenewalQEC.Methods
