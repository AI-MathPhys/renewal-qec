import RenewalQEC.GComparison
import RenewalQEC.GOverlap
import Mathlib.Analysis.MeanInequalities

/-! # G.5. Bulk criterion, likelihood lifting and tilted moments

The alphabet below can be restricted to the common support. The variable
indexing each fibre pairs a history with its column-flipped counterpart. -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X Y : Type} [Fintype X] [Fintype Y]

def bulk (p r : ℝ) := 1-((1-r)*(1-2.97*p)+0.97*r*p)
def rho (p r : ℝ) := 6*√(bulk p r*(1-bulk p r))

theorem P1 : bulk 0.005 0.008 = 0.0226924 ∧ bulk 0.005 0.008 < 1/2 ∧
    rho 0.005 0.008 < 0.894 ∧ 1 < rho 0.01 0.008 := by
  unfold rho bulk
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 6),sqrt_lt' (by norm_num)]
    norm_num
  · rw [← div_lt_iff₀' (by norm_num : (0:ℝ) < 6),lt_sqrt (by norm_num)]
    norm_num

def weight (t a b : ℝ) := a^t*b^(1-t)

theorem between {t a b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ weight t a b ∧ weight t a b ≤ t*a+(1-t)*b := by
  have hu := sub_nonneg.mpr ht.2
  have hn := le_min ha hb
  refine ⟨?_,geom_mean_le_arith_mean2_weighted ht.1 hu ha hb (by ring)⟩
  by_cases h : min a b = 0
  · rw [h]; unfold weight; positivity
  have hl := lt_of_le_of_ne hn (Ne.symm h)
  have hh := mul_le_mul (rpow_le_rpow hn (min_le_left a b) ht.1)
    (rpow_le_rpow hn (min_le_right a b) hu) (by positivity) (by positivity)
  rw [← rpow_add hl,show t+(1-t)=1 by ring,rpow_one] at hh
  exact hh

omit [Fintype Y] in
theorem fibre {C : ℝ} {n : ℕ} (w : Y → X → ℝ) (hw : ∀ y x, 0 ≤ w y x)
    (a b : Y → X → Fin n → ℝ) (hb : ∀ y x i, 0 ≤ b y x i)
    (hu : ∀ y x i, a y x i ≤ exp C*b y x i)
    (hl : ∀ y x i, exp (-C)*b y x i ≤ a y x i) (y : Y) :
    let A := ∑ x, w y x*∏ i, a y x i
    let B := ∑ x, w y x*∏ i, b y x i
    exp (-(C*n))*B ≤ A ∧ A ≤ exp (C*n)*B := by
  have h (c : ℝ) (x : X) :
      (∏ i, exp c*b y x i) = exp (c*n)*∏ i, b y x i := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,mul_comm c]
  have ha x i := (mul_nonneg (exp_pos (-C)).le (hb y x i)).trans (hl y x i)
  dsimp only
  rw [mul_sum,mul_sum,← neg_mul]
  constructor <;> refine sum_le_sum fun x _ => ?_
  · rw [mul_left_comm,← h]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => mul_nonneg
      (exp_pos _).le (hb y x i)) (fun i _ => hl y x i)) (hw y x)
  · rw [mul_left_comm (exp _),← h]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => ha x i)
      (fun i _ => hu y x i)) (hw y x)

theorem P2 {A B : Y → ℝ} (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (h1 : ∑ i, A i = 1) (h2 : ∑ i, B i = 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, exp (-c)*B i ≤ A i) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exp (-c) ≤ moment A B t ∧ moment A B t ≤ 1 := by
  constructor
  · calc
      _ = ∑ i, exp (-c)*B i := by rw [← mul_sum,h2,mul_one]
      _ ≤ _ := sum_le_sum fun i _ => (le_min (h i)
        (mul_le_of_le_one_left (hb i) (exp_le_one_iff.mpr (by linarith)))).trans
        (between ht (ha i) (hb i)).1
  · refine (sum_le_sum (s := univ) fun i _ => (between ht (ha i) (hb i)).2).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,h1,h2]; linarith

end
end RenewalQEC.Distance.Surface
