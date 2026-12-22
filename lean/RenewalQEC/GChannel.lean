import RenewalQEC.GSurface

/-! # G.5. Common-channel inequalities for block gluing and reduced records -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X Y : Type} [Fintype X] [Fintype Y] {t : ℝ} {a b : X → ℝ}

theorem holder (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    moment a b t ≤ weight t (∑ i, a i) (∑ i, b i) := by
  have hu := sub_nonneg.mpr ht.2
  have h0 : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => ha i
  have h1 : 0 ≤ ∑ i, b i := sum_nonneg fun i _ => hb i
  rcases h0.eq_or_lt with h|h
  · have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (f := a) (fun i _ => ha i)).mp h.symm
    have he (i : X) := hh i (mem_univ i)
    rcases ht.1.eq_or_lt with rfl|h'
    · simp [moment,weight]
    · simp [moment,weight,he,zero_rpow h'.ne']
  rcases h1.eq_or_lt with h'|h'
  · have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (f := b) (fun i _ => hb i)).mp h'.symm
    have he (i : X) := hh i (mem_univ i)
    rcases ht.2.eq_or_lt with rfl|h''
    · simp [moment,weight]
    · simp [moment,weight,he,zero_rpow (sub_pos.mpr h'').ne']
  rw [← div_le_one (by unfold weight; positivity : 0 < weight t (∑ i, a i) (∑ i, b i))]
  unfold moment weight
  rw [sum_div]
  calc
    _ ≤ ∑ i, (t*(a i/(∑ j, a j))+(1-t)*(b i/(∑ j, b j))) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_div_mul_comm,← div_rpow (ha i) h.le,← div_rpow (hb i) h'.le]
      exact (between ht (div_nonneg (ha i) h.le) (div_nonneg (hb i) h'.le)).2
    _ = 1 := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div,div_self h.ne',div_self h'.ne']
      ring

theorem channel (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {K : X → Y → ℝ} (hk : ∀ i y, 0 ≤ K i y) (hn : ∀ i, ∑ y, K i y = 1)
    {P Q : Y → ℝ} (hp : ∀ y, (∑ i, K i y*a i) ≤ P y)
    (hq : ∀ y, (∑ i, K i y*b i) ≤ Q y) :
    moment a b t ≤ moment P Q t ∧ (∑ i, min (a i) (b i)) ≤ ∑ y, min (P y) (Q y) := by
  have push (f : X → ℝ) : (∑ i, f i) = ∑ y, ∑ i, K i y*f i := by
    rw [sum_comm]; simp only [← sum_mul,hn,one_mul]
  constructor
  · unfold moment
    rw [push]
    refine sum_le_sum fun y _ => ?_
    have h1 (i) : K i y*(a i ^ t*b i ^ (1-t)) = (K i y*a i)^t*(K i y*b i)^(1-t) := by
      rw [mul_rpow (hk i y) (ha i),mul_rpow (hk i y) (hb i),mul_mul_mul_comm,
        ← rpow_add_of_nonneg (hk i y) ht.1 (sub_nonneg.mpr ht.2),
        show t+(1-t)=1 by ring,rpow_one]
    simp_rw [h1]
    have ha' i := mul_nonneg (hk i y) (ha i)
    have hb' i := mul_nonneg (hk i y) (hb i)
    refine (holder ht ha' hb').trans ?_
    have hl := sum_nonneg (s := univ) fun i _ => ha' i
    have hr := sum_nonneg (s := univ) fun i _ => hb' i
    exact mul_le_mul (rpow_le_rpow hl (hp y) ht.1) (rpow_le_rpow hr (hq y) (sub_nonneg.mpr ht.2))
      (rpow_nonneg hr _) (rpow_nonneg (hl.trans (hp y)) _)
  · rw [push]
    exact sum_le_sum fun y _ => le_min
      ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hk i y)).trans (hp y))
      ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hk i y)).trans (hq y))

theorem matching_event (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {c : X → ℝ} (hl : ∀ i, c i ≤ a i) (hr : ∀ i, c i ≤ b i) :
    (∑ i, c i) ≤ moment a b t :=
  sum_le_sum fun i _ => (le_min (hl i) (hr i)).trans (between ht (ha i) (hb i)).1

end
end RenewalQEC.Distance.Surface
