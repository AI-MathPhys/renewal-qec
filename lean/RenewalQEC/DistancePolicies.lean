import RenewalQEC.DistanceWalsh
import RenewalQEC.DistanceDual

/-! # F.5. Policy comparison on exact detector tables

These identities apply to any finite detector space. Logical ties favor
false, and selection ties favor the first source.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {Y : Type} [Fintype Y]

def mapZero (W : Y → Bool → ℝ) (y : Y) := decide (W y false < W y true)
def selectB (A B : Y → Bool → ℝ) (y : Y) :=
  decide (A y false + A y true < B y false + B y true)
def selector (A B : Y → Bool → ℝ) (y : Y) :=
  if selectB A B y then mapZero B y else mapZero A y

def average (A B : Y → Bool → ℝ) := mapZero (mixture A B 1 1)

theorem policy_loss (W : Y → Bool → ℝ) (f : Y → Bool) :
    risk W (deterministicDecoder f) = ∑ y, if f y then W y false else W y true := by
  unfold risk
  refine Finset.sum_congr rfl fun y _ => ?_
  cases h : f y <;> simp [h,deterministicDecoder]

theorem optimal_zero (W : Y → Bool → ℝ) :
    risk W (deterministicDecoder (mapZero W)) = bayesRisk W := by
  rw [policy_loss,bayesRisk_bool]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : W y false < W y true
  · simp [mapZero,h,min_eq_left h.le]
  simp [mapZero,h,min_eq_right (le_of_not_gt h)]

theorem average_optimal (A B : Y → Bool → ℝ) (δ : RandomizedDecoder Y Bool) :
    let f := deterministicDecoder (average A B)
    risk A f + risk B f ≤ risk A δ + risk B δ := by
  have h (ε : RandomizedDecoder Y Bool) :
      risk A ε + risk B ε = risk (mixture A B 1 1) ε := by
    simp only [risk,mixture,one_mul,add_mul,Finset.sum_add_distrib]
  dsimp [average]
  rw [h,h,optimal_zero]
  exact bayesRisk_le_risk _ _

omit [Fintype Y] in
theorem average_margin (A B : Y → Bool → ℝ) (y : Y) :
    average A B y = decide (0 < (A y true-A y false)+(B y true-B y false)) := by
  simp [average,mapZero,mixture,decide_eq_decide]
  constructor <;> intro h <;> linarith

omit [Fintype Y] in
theorem rescale_policies (A B : Y → Bool → ℝ) {c : ℝ} (hc : 0 < c) :
    let a := fun y l => c*A y l
    let b := fun y l => c*B y l
    mapZero a = mapZero A ∧ selector a b = selector A B ∧ average a b = average A B := by
  dsimp
  have h (W : Y → Bool → ℝ) : mapZero (fun y l => c*W y l) = mapZero W := by
    funext y; simp [mapZero,hc]
  refine ⟨h _,?_,?_⟩
  · funext y; simp [selector,h,selectB,← mul_add,hc]
  · funext y; simp [average,mapZero,mixture,← mul_add,hc]

theorem risk_from_numerators (A : Y → Bool → ℝ) {d : ℝ} (hd : 0 < d) (f : Y → Bool) :
    let W := fun y l => A y l / d
    let a := ∑ y, min (A y false) (A y true)
    let r := ∑ y, if f y then A y false else A y true
    bayesRisk W = a/d ∧ risk W (deterministicDecoder f) = r/d ∧
    (risk W (deterministicDecoder f) - bayesRisk W)/bayesRisk W = (r-a)/a := by
  let W := fun y l => A y l / d
  have h1 : bayesRisk W = bayesRisk A / d := by
    rw [bayesRisk_bool,bayesRisk_bool,Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold W
    rcases le_total (A y false) (A y true) with h|h
    · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hd.le)]
    · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hd.le)]
  have h2 : risk W (deterministicDecoder f) = risk A (deterministicDecoder f) / d := by
    simp only [risk,W,Finset.sum_div,div_mul_eq_mul_div]
  rw [bayesRisk_bool A] at h1
  rw [policy_loss A] at h2
  refine ⟨h1,h2,?_⟩
  dsimp only
  unfold W at h1 h2
  rw [h1,h2,← sub_div,div_div_div_cancel_right₀ hd.ne']

theorem selector_excess (A B : Y → Bool → ℝ) (ha : ∀ y l, 0 ≤ A y l) :
    risk A (deterministicDecoder (selector A B)) - bayesRisk A ≤
      ∑ y, if selectB A B y then A y false + A y true else 0 := by
  rw [← optimal_zero A]
  apply (prop_S4_reference_disagreement_bound A ha (mapZero A) (selector A B)).trans
  refine Finset.sum_le_sum fun y _ => ?_
  cases h : selectB A B y
  · simp [selector,h]
  · simp only [↓reduceIte,Fintype.sum_bool]
    split
    · exact le_of_eq (add_comm _ _)
    · exact add_nonneg (ha _ _) (ha _ _)


end
end RenewalQEC.Distance
