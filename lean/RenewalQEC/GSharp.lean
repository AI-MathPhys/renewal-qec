import RenewalQEC.GCompact
import RenewalQEC.IntervalPower

/-! # G.1. Two-sided estimates with their quantifiers and constants -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset
namespace SuppG
variable {X : Type} [Fintype X] [Nonempty X] {A C : X → ℝ}

theorem sharp_at_minimum (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i)
    (hd : ∃ i, A i ≠ C i) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hm : ∀ u ∈ Set.Icc (0:ℝ) 1, moment A C t ≤ moment A C u) :
    ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ n : ℕ,
      c*moment A C t^n ≤ √((n:ℝ)+1)*overlap A C n ∧
      √((n:ℝ)+1)*overlap A C n ≤ k*moment A C t^n := by
  let Z := moment A C t
  have hz : 0 < Z := sum_pos (fun i _ => mul_pos (rpow_pos_of_pos (ha i) _)
    (rpow_pos_of_pos (hc i) _)) univ_nonempty
  let μ := fun i => A i ^ t * C i ^ (1-t)/Z
  let L := fun i => log (A i)-log (C i)
  have hp (i) : 0 < μ i := div_pos
    (mul_pos (rpow_pos_of_pos (ha i) _) (rpow_pos_of_pos (hc i) _)) hz
  let V := ∑ i, μ i*(L i)^2
  have hv : 0 < V := by
    obtain ⟨i,hi⟩ := hd
    have hi' : L i ≠ 0 := sub_ne_zero.mpr (fun h => hi (log_injOn_pos (ha i) (hc i) h))
    exact sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (hp i) (sq_pos_of_ne_zero hi')⟩
  let B := 1 + ∑ i, |L i|
  have hb : 0 < B := by unfold B; positivity
  have hh : Centered μ L B V := by
    refine ⟨fun i => (hp i).le,?_,stationary ha hc ht hm,?_,rfl,hv,hb⟩
    · unfold μ
      rw [← sum_div]; exact div_self hz.ne'
    · intro i
      exact (single_le_sum (f := fun j => |L j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
  let r := min t (1-t)
  have hr : 0 < r := lt_min ht.1 (sub_pos.mpr ht.2)
  exact ⟨V/(12*B^2*exp B),2*B/(r*exp (-(r*B))*V),by positivity,by positivity,
    (tilt_of_powers ha hc hz t).sharp hh hr (min_le_left _ _)
      (by unfold r; linarith [min_le_right t (1-t)])⟩

end SuppG

namespace Box
variable {K m : ℕ} {p e : ℝ} {P : Law K m p}

def oracleConst (e p : ℝ) := min (p/4) (floorConst e/2)

theorem const_pos (he : 0 < e) (he' : e ≤ 1) (hp : 0 < p) : 0 < oracleConst e p :=
  lt_min (by positivity) (half_pos (floor_pos he he'))

theorem oracle_sharp (h : Box e P) :
    oracleConst e p*P.base^(2*m+1) ≤ √((2:ℝ)*m+2)*bayesRisk P.tab ∧
    √((2:ℝ)*m+2)*bayesRisk P.tab ≤ (32+5*(K:ℝ))*P.base^(2*m+1) := by
  refine ⟨?_,P.oracle_upper h.room⟩
  unfold Law.base oracleConst
  rcases le_total (2*√(p*P.a)) P.aff with hu|hu
  · rw [max_eq_right hu]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg P.aff_pos.le _)).trans ?_
    linarith only [h.floor]
  rw [max_eq_left hu]
  have hp := P.hp
  have ha := P.posA
  have ha' := h.bounds.1.2
  have hi : 2*√(p*P.a) ≤ 2 := by
    have h1 : p ≤ 1 := by linarith [h.room]
    linarith [sqrt_le_one.mpr (mul_le_one₀ h1 ha.le ha')]
  have hs : √((m:ℝ)+1) ≤ √((2:ℝ)*m+2) :=
    sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hf := (Interval.oracle_scale hp ha m).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) (P.floor ha le_rfl)
    (top_pos m hp ha).le (by positivity))
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity :
    0 ≤ (2*√(p*P.a))^(2*m+1))).trans ?_
  rw [pow_succ]
  linarith only [hf,mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ p*(2*√(p*P.a))^(2*m))]

end Box
end
end RenewalQEC.Distance
