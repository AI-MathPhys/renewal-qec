import RenewalQEC.GPinProject

/-! # G.5. Sum over all shifts for two prescribed patterns -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem markedA_nn (p q r : ℝ) (a b : Pattern m) (x : Errors m) (t : ContactBits m) :
    0 ≤ markedA p q r a b x t := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sqrt_nonneg _

theorem marked_contact_cost (h : Params p v q r) (hp : p ≤ 1/16)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (a b : Pattern m) (u : ℕ → Bool) (x : Errors m)
    {k : ℕ} (B : Finset (Fin (2*m))) (hB : B.card ≤ 2*k)
    (h1 : ∀ i ∈ B, (u i.val || u (i.val+1)) = true)
    (h2 : ∀ i ∉ B, ∀ t, a.1 (spoke (i,t)) = none ∧ b.1 (spoke (i,t)) = none) :
    ∑ t, markedA p q r a b x t / Surface.bridge q^Line.unpaid u t ≤
      √(pinMass p r a*pinMass p r b)*(localFactor p q ^ (2*m)*16^k) := by
  have hl := product_charge h hp hq u B hB _ _ (pairLaw_prob h a.1) (pairLaw_prob h b.1)
    h1 (fun i hi => ⟨pairLaw_eq _ _ _ _ (fun t => (h2 i hi t).1),
      pairLaw_eq _ _ _ _ (fun t => (h2 i hi t).2)⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sqrt_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (marked_bound h a b x t)
    (pow_nonneg (Line.bridge_range hq).1.le _)

theorem pattern_cost (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1) (hp : p ≤ 1/16)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (ha : v ≤ 0.75) (hb : w ≤ 0.75)
    (a b : Pattern m) (x : Errors m) {I : Type} [Fintype I] (L R len : I → ℕ)
    (hs : ∀ i : Axis m, x i = true → ∃ j, L j ≤ i.val ∧ i.val < R j)
    (hl : ∀ j, R j-L j ≤ len j)
    {k : ℕ} (B : Finset (Fin (2*m))) (hB : B.card ≤ 2*k)
    (h1 : ∀ i ∈ B, (Line.covered L R i.val || Line.covered L R (i.val+1)) = true)
    (h2 : ∀ i ∉ B, ∀ t, a.1 (spoke (i,t)) = none ∧ b.1 (spoke (i,t)) = none) :
    ∑ t, markedA p q r a b x t * J v w q (x,t) ≤
      √(pinMass p r a*pinMass p r b)*(localFactor p q ^ (2*m)*16^k) *
        (Line.H (side m) v w q 0 (1/2)/(0.15^(∑ i, len i)*Surface.bridge q^(2*Fintype.card I))) := by
  have hm := marked_contact_cost h hp hq a b (Line.covered L R) x B hB h1 h2
  have hv := reference h hq
  have hx := reference {h with recur := hw} hq
  have hc := (Line.bridge_range hq).1
  have ht := Line.H_pos hv hx (side m) (1/2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  refine (mul_le_mul_of_nonneg_left (Line.interval_P10 L R hv hx ha hb (x,t) hs len hl)
    (markedA_nn p q r a b x t)).trans_eq ?_
  rw [pow_add]
  simp only [side,div_eq_mul_inv,mul_inv_rev]
  ring

end
end RenewalQEC.Distance.Surface.Square.Column
