import RenewalQEC.DistanceOrbit

import Mathlib.Data.Nat.Choose.Sum

/-! # F.2–3. Odd binomial tails and the central term -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


def topTerm (m : ℕ) (p a : ℝ) := Nrows m * p^(m+1) * a^m

def majSum (m : ℕ) (p a : ℝ) :=
  ∑ R : Finset (Places m), if m < R.card then p^R.card * a^(2*m+1-R.card) else 0

theorem rows_pos (m : ℕ) : 0 < Nrows m := by
  unfold Nrows
  exact_mod_cast Nat.choose_pos (by omega : m+1 ≤ 2*m+1)

theorem central_max (m k : ℕ) : ((2*m+1).choose k : ℝ) ≤ Nrows m := by
  unfold Nrows
  rw [← Nat.choose_symm (by omega : m+1 ≤ 2*m+1),show 2*m+1-(m+1) = m by omega]
  exact_mod_cast (show (2*m+1).choose k ≤ (2*m+1).choose m by
    simpa only [show (2*m+1)/2 = m by omega] using Nat.choose_le_middle k (2*m+1))

theorem central_lower (m : ℕ) : (2:ℝ)^(2*m+1) ≤ (2*(m:ℝ)+2) * Nrows m := by
  calc
    _ = ∑ k ∈ Finset.range (2*m+1+1), ((2*m+1).choose k : ℝ) := by
      exact_mod_cast (Nat.sum_range_choose (2*m+1)).symm
    _ ≤ ∑ _k ∈ Finset.range (2*m+1+1), Nrows m :=
      Finset.sum_le_sum fun k _ => central_max m k
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring

theorem top_pos {a : ℝ} (m : ℕ) (hp : 0 < p) (ha : 0 < a) : 0 < topTerm m p a := by
  unfold topTerm
  have := rows_pos m
  positivity

theorem major_constant (m : ℕ) (f : ℕ → ℝ) :
    (∑ R : Finset (Places m), if m < R.card then f R.card else 0) =
    ∑ j ∈ Finset.range (m+1), ((2*m+1).choose (m+1+j) : ℝ) * f (m+1+j) := by
  rw [← Finset.sum_filter]
  have hh : ∀ R ∈ (Finset.univ : Finset (Finset (Places m))).filter (fun R => m < R.card),
      R.card - (m+1) ∈ Finset.range (m+1) := by
    intro R _
    have h : R.card ≤ 2*m+1 := by simpa using R.card_le_univ
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun R => R.card - (m+1)) hh]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : ((Finset.univ : Finset (Finset (Places m))).filter (fun R => m < R.card)).filter
      (fun R => R.card - (m+1) = j) = Finset.univ.powersetCard (m+1+j) := by
    ext R
    simp [Finset.mem_powersetCard]
    omega
  rw [hf]
  trans ∑ _R ∈ (Finset.univ : Finset (Places m)).powersetCard (m+1+j), f (m+1+j)
  · exact Finset.sum_congr rfl fun _ h => congrArg f (Finset.mem_powersetCard.mp h).2
  · simp [Finset.card_powersetCard]

theorem top_le_maj {a : ℝ} (m : ℕ) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    topTerm m p a ≤ majSum m p a := by
  rw [majSum,major_constant m (fun k => p^k * a^(2*m+1-k))]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    ((2*m+1).choose (m+1+j) : ℝ) * (p^(m+1+j)*a^(2*m+1-(m+1+j)))) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.succ_pos m)))
  simp [topTerm,Nrows,show 2*m+1-(m+1) = m by omega,mul_assoc]

theorem maj_le_top {a : ℝ} (m : ℕ) (hp : 0 ≤ p) (ha : p < a) :
    majSum m p a ≤ topTerm m p a / (1-p/a) := by
  have h := hp.trans_lt ha
  have hn := rows_pos m
  have hx : 0 < 1 - p/a := sub_pos.mpr ((div_lt_one h).mpr ha)
  rw [majSum,major_constant m (fun k => p^k * a^(2*m+1-k))]
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), topTerm m p a * (p/a)^j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      refine (mul_le_mul_of_nonneg_right (central_max m (m+1+j)) (by positivity :
        0 ≤ p^(m+1+j)*a^(2*m+1-(m+1+j)))).trans_eq ?_
      rw [topTerm,pow_add,div_pow,← mul_div_assoc,eq_div_iff (by positivity)]
      have he : a^(2*m+1-(m+1+j)) * a^j = a^m := by rw [← pow_add]; congr 1; omega
      rw [← he]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum,le_div_iff₀ hx,mul_assoc]
      have ht : (∑ j ∈ Finset.range (m+1), (p/a)^j) * (1-p/a) = 1-(p/a)^(m+1) := by
        linarith [geom_sum_mul (p/a) (m+1)]
      rw [ht]
      exact mul_le_of_le_one_right (by unfold topTerm; positivity) (by simp; positivity)

end
end RenewalQEC.Distance
