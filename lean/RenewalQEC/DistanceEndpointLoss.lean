import RenewalQEC.DistanceMajorities
import RenewalQEC.DistanceUniform

/-! # F.3. The two endpoint majorities and their simultaneous probability -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


variable {h : ℝ}

def endEntry (h p : ℝ) (b c : Bool) :=
  if b then (if c then 3*p/4 else p/4) else (if c then p/4 else h-p/4)

def endMass (h p : ℝ) (x y : BitVecAt m) := ∏ i, endEntry h p (x i) (y i)

def bothLoss (m : ℕ) (h p : ℝ) :=
  ∑ x : BitVecAt m, ∑ y : BitVecAt m,
    if majorBit x ∧ majorBit y then endMass h p x y else 0

theorem end_symm (h p : ℝ) (x y : BitVecAt m) : endMass h p x y = endMass h p y x := by
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> rfl

theorem end_nn (hp : 0 < p) (hh : p < h) (x y : BitVecAt m) : 0 ≤ endMass h p x y := by
  refine Finset.prod_nonneg fun i _ => ?_
  unfold endEntry; split_ifs <;> linarith

theorem marginal (m : ℕ) (h p : ℝ) :
    (∑ x : BitVecAt m, ∑ y : BitVecAt m, if majorBit x then endMass h p x y else 0) =
    majSum m p h := by
  rw [← sum_maj]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : m < (bits x).card
  · simp only [majorBit,decide_eq_true_eq,if_pos hx,endMass]
    rw [← Fintype.prod_sum (fun i c => endEntry h p (x i) c),
      ← show (∏ i, bitMass h p (x i)) = p^(bits x).card * h^(2*m+1-(bits x).card)
        from bits_product x (bitMass h p)]
    exact Finset.prod_congr rfl fun i _ => by
      cases x i <;> simp [bitMass,endEntry]; ring
  · simp [majorBit,hx]

theorem majority_xor (m : ℕ) (h p : ℝ) :
    (∑ x : BitVecAt m, ∑ y : BitVecAt m, if majorBit x = majorBit y then 0 else endMass h p x y) =
    2*(majSum m p h - bothLoss m h p) := by
  have hr : (∑ x : BitVecAt m, ∑ y : BitVecAt m, if majorBit y then endMass h p x y else 0) =
      majSum m p h := by
    rw [Finset.sum_comm,← marginal]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [end_symm h p x y]
  rw [mul_sub,two_mul (majSum m p h)]
  conv_rhs => lhs; lhs; rw [← hr]
  conv_rhs => lhs; rhs; rw [← marginal]
  unfold bothLoss
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases majorBit x <;> cases majorBit y <;> simp; ring

theorem exp_marginal (x : BitVecAt m) (h p : ℝ) :
    (∑ y : BitVecAt m, endMass h p x y * 2^(bits y).card) =
    (7*p/4)^(bits x).card * (h+p/4)^(2*m+1-(bits x).card) := by
  let f (i : Places m) (b : Bool) := endEntry h p (x i) b * (if b then 2 else 1)
  have hu : (∑ y : BitVecAt m, endMass h p x y * 2^(bits y).card) = ∑ y : BitVecAt m, ∏ i, f i (y i) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold f
    rw [Finset.prod_mul_distrib,bits_product y (fun b => if b then 2 else 1)]
    simp [endMass]
  rw [hu,← Fintype.prod_sum f]
  let v (b : Bool) := if b then 7*p/4 else h+p/4
  trans ∏ i, v (x i)
  · exact Finset.prod_congr rfl fun i _ => by cases hx : x i <;> simp [f,endEntry,v,hx] <;> ring
  · exact bits_product x v

theorem both_chernoff (m : ℕ) (hp : 0 < p) (hh : p < h) :
    0 ≤ bothLoss m h p ∧ bothLoss m h p * 2^(m+1) ≤ majSum m (7*p/4) (h+p/4) := by
  unfold bothLoss
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split
      · exact end_nn hp hh _ _
      · exact le_rfl
  rw [Finset.sum_mul,← sum_maj]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : m < (bits x).card
  · rw [if_pos hx,← exp_marginal x h p,Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    split
    · rename_i he
      have hy : m < (bits y).card := of_decide_eq_true he.2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hy)
        (end_nn hp hh x y)
    · rw [zero_mul]
      exact mul_nonneg (end_nn hp hh x y) (by positivity)
  · simp [majorBit,hx]

theorem endpoint_risk (P Q : Law K m p) (hh : p < h)
    (hP : P.prob = renewal K h p (3/4)) (hQ : Q.prob = markov K h p) :
    P.boundaryLoss Q.opt = 2*(majSum m p h - bothLoss m h p) := by
  rw [Law.boundaryLoss,← (zipEquiv m).sum_comp,Fintype.sum_prod_type,← majority_xor]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change P.loss Q.opt (boundaryHist K (zipEnds x y)) = _
  have he := Q.markov_decision hh hQ x y
  have h0 := P.hp.trans hh
  by_cases hx : majorBit x = majorBit y
  · rw [Law.loss,if_pos (not_ne_iff.mp (mt he.mp (not_not.mpr hx))),if_pos hx]
  rw [Law.loss,if_neg (he.mpr hx),if_neg hx,P.edge_mass]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← P.edge_site,hP,boundary_B P.posK P.hp hh]
  simp only [zipEnds]
  cases x i <;> cases y i <;> simp [boundaryMass,endEntry,bern] <;> field_simp; ring


end
end RenewalQEC.Distance
