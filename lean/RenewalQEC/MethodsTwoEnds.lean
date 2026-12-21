import RenewalQEC.DistanceEndpointLoss

/-! # F.3. Exact endpoint law for arbitrary recurrence and an adjustable exponential moment -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Ends

variable {m : ℕ} {p h v t : ℝ}

def cell (h p v : ℝ) (x y : Bool) :=
  if x then (if y then p*v else p*(1-v))
  else (if y then p*(1-v) else h-p*(1-v))

def weight (h p v : ℝ) (x y : BitVecAt m) := ∏ i, cell h p v (x i) (y i)

def both (m : ℕ) (h p v : ℝ) :=
  ∑ x : BitVecAt m, ∑ y : BitVecAt m, if majorBit x ∧ majorBit y then weight h p v x y else 0

def A (p v t : ℝ) := p * (1 + t*v)
def B (h p v t : ℝ) := h + t*p*(1-v)

theorem nonneg (hp : 0 < p) (hh : p < h) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (x y : BitVecAt m) : 0 ≤ weight h p v x y := by
  refine Finset.prod_nonneg fun i _ => ?_
  unfold cell
  split_ifs <;> nlinarith [hv.1,hv.2]

theorem moment (h p v t : ℝ) (x : BitVecAt m) :
    (∑ y : BitVecAt m, weight h p v x y * (1+t)^(bits y).card) =
    A p v t ^ (bits x).card * B h p v t ^ (2*m+1-(bits x).card) := by
  let f (i : Places m) (b : Bool) := cell h p v (x i) b * (if b then 1+t else 1)
  trans ∑ y : BitVecAt m, ∏ i, f i (y i)
  · refine Finset.sum_congr rfl fun y _ => ?_
    unfold f
    rw [Finset.prod_mul_distrib,bits_product y (fun b => if b then 1+t else 1)]
    simp [weight]
  rw [← Fintype.prod_sum f]
  let g := fun b : Bool => if b then A p v t else B h p v t
  trans ∏ i, g (x i)
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases hx : x i <;> simp [g,f,cell,hx,A,B] <;> ring
  · exact bits_product x g

theorem bound (m : ℕ) (hp : 0 < p) (hh : p < h) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) :
    0 ≤ both m h p v ∧ both m h p v * (1+t)^(m+1) ≤ majSum m (A p v t) (B h p v t) := by
  have hn := nonneg (m := m) hp hh hv
  unfold both
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split
      · exact hn _ _
      · exact le_rfl
  rw [Finset.sum_mul,← sum_maj]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : m < (bits x).card
  · rw [if_pos hx,← moment,Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    split
    · rename_i he
      have hy : m < (bits y).card := of_decide_eq_true he.2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right ht) hy)
        (hn x y)
    · rw [zero_mul]
      exact mul_nonneg (hn x y) (by positivity)
  · simp [majorBit,hx]

theorem marginal (m : ℕ) (h p v : ℝ) :
    (∑ x : BitVecAt m, ∑ y : BitVecAt m, if majorBit x then weight h p v x y else 0) =
      majSum m p h := by
  rw [← sum_maj]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : m < (bits x).card
  · simp only [majorBit,decide_eq_true_eq,if_pos hx]
    simpa [A,B] using moment h p v 0 x
  · simp [majorBit,hx]

theorem xor_loss (m : ℕ) (h p v : ℝ) :
    (∑ x : BitVecAt m, ∑ y : BitVecAt m, if majorBit x = majorBit y then 0 else weight h p v x y) =
    2*(majSum m p h - both m h p v) := by
  have hr : (∑ x : BitVecAt m, ∑ y : BitVecAt m, if majorBit y then weight h p v x y else 0) =
      majSum m p h := by
    rw [Finset.sum_comm,← marginal m h p v]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hs : weight h p v x y = weight h p v y x := by
      refine Finset.prod_congr rfl fun i _ => ?_
      cases x i <;> cases y i <;> rfl
    rw [hs]
  rw [mul_sub,two_mul (majSum m p h)]
  conv_rhs => lhs; lhs; rw [← hr]
  conv_rhs => lhs; rhs; rw [← marginal m h p v]
  unfold both
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases majorBit x <;> cases majorBit y <;> simp
  ring

end Ends
end
end RenewalQEC.Methods
