import RenewalQEC.GCoversAll

/-! # G.5. Sum over all opposite assignments for a fixed trail family -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def edgeCost (t : ℝ) := 2*√(t*(1-t))

theorem cost_choices (h : Params p v q r) (D : Bundle m) :
    ∑ x : Bits D, √(pinMass p r (assign D x).first * pinMass p r (assign D x).second) =
      edgeCost (terminalRate p 0.03 r)^(sites D.1.val).card * edgeCost r^D.2.card := by
  have ht := terminal_interior h
  rw [Fintype.sum_prod_type,← maskSet_size D.1.property,edgeCost,edgeCost,
    ← sum_choices ht,← sum_choices h.late,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change √((choiceMass (terminalRate p 0.03 r) (maskSet D.1.val) x * choiceMass r D.2 y) * (choiceMass (terminalRate p 0.03 r) (maskSet D.1.val) (fun i => !(x i)) *
    choiceMass r D.2 (fun i => !(y i)))) = _
  rw [mul_mul_mul_comm,sqrt_mul (mul_nonneg (choice_nn ht _ _) (choice_nn ht _ _))]

theorem charge_total (h : Params p v q r) (D : Bundle m) :
    ∑ x : Bits D, charge p q r (assign D x) =
      (edgeCost (terminalRate p 0.03 r)^(sites D.1.val).card*edgeCost r^D.2.card)*16^D.1.val.card /
        (0.15^((sites D.1.val).card+D.2.card)*Surface.bridge q^(2*(D.1.val.card+D.2.card))) := by
  have he (x : Bits D) : (∑ i, (assign D x).len i) = (sites D.1.val).card+D.2.card := length_sum D
  simp only [charge,he]
  change (∑ x : Bits D, √(pinMass p r (assign D x).first * pinMass p r (assign D x).second) *
    16^D.1.val.card / (0.15^((sites D.1.val).card+D.2.card)*Surface.bridge q^(2*(D.1.val.card+D.2.card)))) = _
  rw [← sum_div,← sum_mul,cost_choices h]

def weightTrail (p q : ℝ) (s : Support m) :=
  16*(4*√p/0.15)^s.card / (Surface.bridge q)^2
def weightFlip (r q : ℝ) := (2*√r/0.15)/(Surface.bridge q)^2

theorem weight_product (p q : ℝ) {C : Family m} (hc : good C) :
    ∏ s ∈ C, weightTrail p q s =
      16^C.card*(4*√p/0.15)^(sites C).card / (Surface.bridge q)^(2*C.card) := by
  simp only [weightTrail,prod_div_distrib,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,
    sites_size hc,pow_mul]

end
end RenewalQEC.Distance.Surface.Square.Column
