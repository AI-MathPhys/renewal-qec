import RenewalQEC.DistancePartition
import RenewalQEC.DistanceMaj

/-! # F.2–3. Law-independent interior mistakes and their exact mass -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


def minority (m : ℕ) (p c : ℝ) :=
  ∑ R : Finset (Places m), if 0 < R.card ∧ R.card ≤ m then p^R.card * c^(2*m+1-R.card) else 0

theorem minority_bound {c : ℝ} (m : ℕ) (hp : 0 ≤ p) (hc : 0 ≤ c) (hc' : c ≤ p) :
    0 ≤ minority m p c ∧ minority m p c ≤ (2*p)^(2*m+1) := by
  unfold minority
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  calc
    _ ≤ ∑ _R : Finset (Places m), p^(2*m+1) := by
      refine Finset.sum_le_sum fun R _ => ?_
      split
      · have hr : R.card ≤ 2*m+1 := by simpa using R.card_le_univ
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hc' _) (by positivity :
          0 ≤ p^R.card)).trans_eq ?_
        rw [← pow_add,Nat.add_sub_of_le hr]
      · positivity
    _ = _ := by simp [Fintype.card_finset,mul_pow]

namespace Law
variable (P Q : Law K m p)

def inside := ((K:ℝ)-1) * (majSum m p P.a + minority m p P.c)

theorem split_risk :
    risk P.tab (deterministicDecoder Q.opt) = P.boundaryLoss Q.opt + P.inside := by
  rw [P.partition_loss Q]
  congr 1
  let f (R : Finset (Places m)) := p^R.card * P.even (loseBackground m R.card)^(2*m+1-R.card)
  trans ∑ v ∈ indices K m, f v.2
  · exact Finset.sum_congr rfl fun _ hv => P.index_loss Q hv
  rw [indices,Finset.sum_filter,Fintype.sum_prod_type]
  have hk : 1 ≤ K := P.posK
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hk,Nat.cast_one,inside,majSum,minority,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases h : m < R.card
  · simp [f,loseBackground,even,h,not_le.mpr h,show 0 < R.card by omega]
  · simp [f,loseBackground,even,h,le_of_not_gt h]

theorem split_bayes : bayesRisk P.tab = P.boundaryLoss P.opt + P.inside := by
  rw [← optimal_zero P.tab]
  exact P.split_risk P

theorem floor {a : ℝ} (ha : 0 < a) (ha' : a ≤ P.a) :
    topTerm m p a ≤ bayesRisk P.tab := by
  have hb : 0 ≤ P.boundaryLoss P.opt := Finset.sum_nonneg fun _ _ => P.loss_nn _ _
  have ht : topTerm m p a ≤ majSum m p P.a := by
    refine le_trans ?_ (top_le_maj m P.hp.le P.posA.le)
    unfold topTerm
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ha' _)
      (mul_nonneg (rows_pos _).le (pow_nonneg P.hp.le _))
  have hk : 2 ≤ (K:ℝ) := by exact_mod_cast P.hk
  have hn := (minority_bound m P.hp.le P.hc.le P.hc'.le).1
  rw [P.split_bayes,inside]
  have he := ht.trans (le_add_of_nonneg_right hn)
  exact (he.trans (le_mul_of_one_le_left ((top_pos m P.hp ha).le.trans he)
    (by linarith : (1:ℝ) ≤ K-1))).trans (le_add_of_nonneg_left hb)

end Law

end
end RenewalQEC.Distance
