import RenewalQEC.DistancePolicies
import RenewalQEC.DistanceEndpoints
import RenewalQEC.ConflictDual

/-! # G.4–G.5. Opposite-label overlaps for arbitrary binary experiments

All bounds use the full observed tables. In particular the two directions
are both counted in the overlap, with no symmetry assumption on records. -/
namespace RenewalQEC.Distance.Comparison
noncomputable section
open Finset Real Filter Topology
variable {Y : Type} [Fintype Y] {P Q : Y → Bool → ℝ}

def unitMass (P : Y → Bool → ℝ) (y : Y) (b : Bool) := P y b/bayesRisk P
def U (P Q : Y → Bool → ℝ) :=
  ∑ y, ∑ b, min (unitMass P y b) (unitMass Q y (!b))

theorem U_symm (P Q : Y → Bool → ℝ) : U P Q = U Q P := by
  simp only [U,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  exact sum_congr rfl fun _ _ => by rw [add_comm,min_comm (unitMass P _ false),min_comm (unitMass P _ true)]

theorem U_lower (_hp : ∀ y b, 0 ≤ P y b) (_hq : ∀ y b, 0 ≤ Q y b)
    (ha : 0 < bayesRisk P) (hb : 0 < bayesRisk Q) :
    U P Q ≤ 2*(1+minimax P Q) := by
  obtain ⟨δ,hδ⟩ := minimax_attained P Q
  have h1 (y : Y) (b : Bool) : min (unitMass P y b) (unitMass Q y (!b)) ≤
      unitMass P y b*(1-δ.prob y b) + unitMass Q y (!b)*(1-δ.prob y (!b)) := by
    have hu : δ.prob y b + δ.prob y (!b) = 1 := by
      have hh := δ.sum_one y
      rw [Fintype.sum_bool] at hh
      cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith
    rw [show 1-δ.prob y b=δ.prob y (!b) by linarith,show 1-δ.prob y (!b)=δ.prob y b by linarith]
    let a := unitMass P y b
    let c := unitMass Q y (!b)
    have hl := mul_le_mul_of_nonneg_right (min_le_left a c) (δ.nonneg y (!b))
    have hr := mul_le_mul_of_nonneg_right (min_le_right a c) (δ.nonneg y b)
    change min a c ≤ a*_+c*_
    linarith only [hl,hr,congrArg (fun x => min a c*x) hu]
  have h2 := sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun b _ => h1 y b
  simp only [sum_add_distrib,unitMass,div_mul_eq_mul_div,← sum_div] at h2
  have he (y) : (∑ b, Q y (!b)*(1-δ.prob y (!b))) = ∑ b, Q y b*(1-δ.prob y b) := by
    simp [add_comm]
  simp only [he] at h2
  refine h2.trans ?_
  rw [← hδ,relative,sub_div,sub_div,div_self ha.ne',div_self hb.ne']
  unfold risk
  generalize (∑ y, ∑ b, P y b*(1-δ.prob y b))/bayesRisk P = a
  generalize (∑ y, ∑ b, Q y b*(1-δ.prob y b))/bayesRisk Q = b
  linarith [le_max_left (a-1) (b-1),le_max_right (a-1) (b-1)]

def pool (P Q : Y → Bool → ℝ) (y : Y) (b : Bool) :=
  max (unitMass P y b) (unitMass Q y b)

theorem U_rule (hp : ∀ y b, 0 ≤ P y b) (hq : ∀ y b, 0 ≤ Q y b)
    (ha : 0 < bayesRisk P) (hb : 0 < bayesRisk Q) :
    (risk P (deterministicDecoder (mapZero (pool P Q))) - bayesRisk P)/bayesRisk P ≤ U P Q := by
  let d := mapZero (pool P Q)
  have h (y : Y) : ((if d y then P y false else P y true) -
      min (P y false) (P y true))/bayesRisk P ≤
      ∑ b, min (unitMass P y b) (unitMass Q y (!b)) := by
    let a := unitMass P y false
    let b := unitMass P y true
    let c := unitMass Q y false
    let e := unitMass Q y true
    have ha' : 0 ≤ a := div_nonneg (hp _ _) ha.le
    have hb' : 0 ≤ b := div_nonneg (hp _ _) ha.le
    have hc' : 0 ≤ c := div_nonneg (hq _ _) hb.le
    have he' : 0 ≤ e := div_nonneg (hq _ _) hb.le
    rw [Fintype.sum_bool,sub_div,← min_div_div_right ha.le]
    simp only [Bool.not_true,Bool.not_false]
    change (if d y then P y false else P y true)/bayesRisk P - min a b ≤ min b c+min a e
    by_cases ht : max a c < max b e
    · rw [if_pos (show d y = true from decide_eq_true ht)]
      change a-min a b ≤ _
      have hh := (le_max_left a c).trans ht.le
      rw [le_max_iff] at hh
      rcases hh with h1|h1
      · rw [min_eq_left h1,sub_self]; exact add_nonneg (le_min hb' hc') (le_min ha' he')
      · rw [min_eq_left h1]
        linarith [le_min hb' hc',le_min ha' hb']
    · rw [if_neg (show ¬d y = true from fun h => ht (of_decide_eq_true h))]
      change b-min a b ≤ _
      have hh := (le_max_left b e).trans (le_of_not_gt ht)
      rw [le_max_iff] at hh
      rcases hh with h1|h1
      · rw [min_eq_right h1,sub_self]; exact add_nonneg (le_min hb' hc') (le_min ha' he')
      · rw [min_eq_left h1]
        linarith [le_min ha' he',le_min ha' hb']
  have hh := sum_le_sum (s := univ) fun y _ => h y
  rw [← sum_div,sum_sub_distrib] at hh
  rw [policy_loss]
  conv_lhs => lhs; rhs; rw [bayesRisk_bool]
  exact hh

theorem sandwich (hp : ∀ y b, 0 ≤ P y b) (hq : ∀ y b, 0 ≤ Q y b)
    (ha : 0 < bayesRisk P) (hb : 0 < bayesRisk Q) :
    U P Q / 2 ≤ 1+minimax P Q ∧ 0 ≤ minimax P Q ∧ minimax P Q ≤ U P Q := by
  have h1 := U_rule hp hq ha hb
  have h2 := U_rule hq hp hb ha
  have h : pool Q P = pool P Q := by funext y b; exact max_comm _ _
  rw [h,U_symm Q P] at h2
  obtain ⟨hl,hu⟩ := minimax_le P Q (deterministicDecoder (mapZero (pool P Q))) ha.le
  exact ⟨by linarith only [U_lower hp hq ha hb],hl,hu.trans (max_le h1 h2)⟩

end
end RenewalQEC.Distance.Comparison
