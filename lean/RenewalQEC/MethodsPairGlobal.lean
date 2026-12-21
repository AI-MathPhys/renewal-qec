import RenewalQEC.MethodsPairSector

/-! # A.6. Total excess strictly below the linear asymptote

This is a full-table comparison with the Bayes oracle for each law.
No other records or histories are omitted in the conclusion.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors


def discrepancy (A B : Rec 2 → Bool → ℝ) (y : Rec 2) :=
  |A y false - B y false| + |A y true - B y true|

theorem row_bound (A B : Rec 2 → Bool → ℝ) (t : Rec 2 → ℝ) (y : Rec 2)
    (ht : t y ∈ Set.Icc (0 : ℝ) 1) :
    LP.loss A t y ≤ LP.loss B t y + 2 * discrepancy A B y := by
  have h (d : Bool) : |A y d - B y d| ≤ discrepancy A B y := by
    cases d
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hm : max (A y false) (A y true) ≤ max (B y false) (B y true) + discrepancy A B y := by
    rw [max_le_iff]
    constructor
    · linarith [(abs_le.mp (h false)).2,le_max_left (B y false) (B y true)]
    · linarith [(abs_le.mp (h true)).2,le_max_right (B y false) (B y true)]
  unfold LP.loss
  linarith only [hm,mul_le_mul_of_nonneg_left (abs_le.mp (h false)).1 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (abs_le.mp (h true)).1 ht.1]

theorem discrepancy_limit (b : Bool) :
    Tendsto (fun u => (∑ y, discrepancy (normTable b u) (approxTable b u) y)/u)
      (𝓝[>] 0) (𝓝 0) := by
  have ht (y : Rec 2) : Tendsto (fun u =>
      discrepancy (normTable b u) (approxTable b u) y / u) (𝓝[>] 0) (𝓝 0) := by
    have he := (table_error b y false).abs.add (table_error b y true).abs
    rw [abs_zero,zero_add] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [discrepancy,add_div,abs_div,abs_of_pos (show 0 < u from hu)]
  simp only [Finset.sum_div]
  simpa using tendsto_finsetSum (s := Finset.univ) (fun y _ => ht y)

theorem normalized_bound (b : Bool) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∑ y, LP.loss (normTable b u) (chance u) y < 1/3 := by
  filter_upwards [self_mem_nhdsWithin,Expansion.to_zero.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4), (discrepancy_limit b).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/8)] with u hu hs he
  have h : 0 < u := hu
  have hv : u ∈ Set.Icc (0:ℝ) 1 := ⟨h.le,by linarith⟩
  have hr := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    row_bound (normTable b u) (approxTable b u) (chance u) y (valid hv y)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hr
  linarith only [hr,cost_bound b h hs,(div_lt_iff₀ h).mp he]

/-- One decoder, both laws, the whole observation space. The asymptotic
constant 1/3 cannot be used as an eventual lower bound without slack. -/
theorem below_global :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ δ : RandomizedDecoder (Rec 2) Bool,
      max (reg (table 2 (u^2) (u^2) u) δ) (reg (table 2 (u^2) (3/4) u) δ) < u^2/3 := by
  filter_upwards [self_mem_nhdsWithin,Expansion.to_zero.eventually_lt_const zero_lt_one,
    Filter.eventually_all.mpr normalized_bound] with u hu hs hr
  have h : 0 < u := hu
  have hv : u ∈ Set.Icc (0:ℝ) 1 := ⟨h.le,le_of_lt hs⟩
  let δ := LP.coin (chance u) (valid hv)
  have he (b : Bool) : reg (pathTable b u) δ < u^2/3 := by
    have ht := hr b
    have hh : reg (normTable b u) δ < 1/3 := by
      rw [reg,LP.total]
      exact ht
    have hu2 : 0 < u^2 := by positivity
    rw [reg,excessRisk_eq_sum] at hh
    unfold normTable at hh
    simp only [rescale _ _ _ hu2,← Finset.sum_div] at hh
    rw [reg,excessRisk_eq_sum]
    linarith only [(div_lt_iff₀ hu2).mp hh]
  exact ⟨δ,max_lt (he false) (he true)⟩

end PairFloors
end
end RenewalQEC.Methods
