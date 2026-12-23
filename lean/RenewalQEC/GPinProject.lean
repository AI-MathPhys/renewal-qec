import RenewalQEC.GPinMarginal

/-! # G.5. Projecting a pair of prescribed assignments to the contact coordinates -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev Face (m : ℕ) := Rem m × Errors m

def marked (p q r : ℝ) (a : Pattern m) (o : Face m) (s : ContactBits m) :=
  bill (pinned p q r a) (fun z => (fixed z,delta z)) (o.1,o.2,s)

def slide (x : Errors m) (o : Face m) : Face m := (o.1,o.2+x)

theorem slide_inv (x : Errors m) : Function.Involutive (slide x) := by
  intro o
  have hx : x+x = 0 := add_eq_zero_iff_eq_neg.mpr rfl
  simp [slide,add_assoc,hx]

theorem marked_nn (h : Params p v q r) (a : Pattern m) (o : Face m) (s : ContactBits m) :
    0 ≤ marked p q r a o s := sum_nonneg fun _ _ => ite_nonneg (pinned_bounds h a _).1 le_rfl

theorem marked_sum (h : Params p v q r) (a : Pattern m) (s : ContactBits m) :
    ∑ o, marked p q r a o s = pinMass p r a * ∏ i, pairLaw p r a.1 i (s i) := by
  rw [← pin_contacts h]
  unfold marked bill
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have he (o : Face m) :
      (fixed z,delta z) = (o.1,o.2,s) ↔ (fixed z,(delta z).1) = o ∧ (delta z).2 = s := by
    rcases o with ⟨x,y⟩
    simp only [Prod.ext_iff,and_assoc]
  by_cases ht : (delta z).2 = s <;> simp [he,ht]

theorem marked_pair (h : Params p v q r) (a b : Pattern m) (x : Errors m)
    (s t : ContactBits m) :
    (∑ o, √(marked p q r a o s*marked p q r b (slide x o) (s+t))) ≤
      √(pinMass p r a*pinMass p r b) *
      ∏ i, √(pairLaw p r a.1 i (s i)*pairLaw p r b.1 i (s i+t i)) := by
  have hh := Line.cs_root (fun o => marked_nn h a o s)
    (fun o => marked_nn h b (slide x o) (s+t))
  have he : ∑ o, marked p q r b (slide x o) (s+t) = ∑ o, marked p q r b o (s+t) :=
    Equiv.sum_comp (slide_inv x).toPerm (fun o => marked p q r b o (s+t))
  rw [he,marked_sum h,marked_sum h,mul_mul_mul_comm,sqrt_mul
    (mul_pos (pinMass_pos h a) (pinMass_pos h b)).le,← prod_mul_distrib,sqrt_prod _
      (fun i _ => mul_nonneg ((pairLaw_prob h a.1 i).nn _) ((pairLaw_prob h b.1 i).nn _))] at hh
  exact hh

def markedA (p q r : ℝ) (a b : Pattern m) (x : Errors m) (t : ContactBits m) :=
  ∑ s, ∑ o, √(marked p q r a o s*marked p q r b (slide x o) (s+t))

theorem marked_bound (h : Params p v q r) (a b : Pattern m) (x : Errors m) (t : ContactBits m) :
    markedA p q r a b x t ≤ √(pinMass p r a*pinMass p r b) *
      ∏ i, hitAffinity (pairLaw p r a.1 i) (pairLaw p r b.1 i) (t i) := by
  refine (sum_le_sum (s := univ) fun s _ => marked_pair h a b x s t).trans_eq ?_
  rw [← mul_sum]
  unfold hitAffinity
  rw [Fintype.prod_sum]

end
end RenewalQEC.Distance.Surface.Square.Column
