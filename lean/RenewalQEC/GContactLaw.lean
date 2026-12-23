import RenewalQEC.GContactBits

/-! # G.5. The full square is a common channel of the measured reference line -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem inflate_law (v q r : ℝ) (b : Back m) (f : Out m → ℝ) :
    (∑ z, ∑ e, column v q r z e*f (outcome (assemble z e b))) =
      ∑ x, Line.joint v q r x*f (observe x b) := by
  rw [← Fintype.sum_prod_type
    (fun z : Sites m × Noise m => column v q r z.1 z.2*f (outcome (assemble z.1 z.2 b))),
    ← (inflate m).sum_comp (fun z => column v q r z.1 z.2*f (outcome (assemble z.1 z.2 b))),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← column_marginal,sum_mul]
  refine sum_congr rfl fun h _ => ?_
  change column v q r (siteVec x h) (readVec x h)*f (outcome (sample x h b)) = _
  rw [ignore_hidden]

theorem observe_law (p v q r : ℝ) (f : Out m → ℝ) :
    (∑ o, mass p v q r o*f o) =
      ∑ b, ambient p q r b*∑ x, Line.joint v q r x*f (observe x b) := by
  have he : ∑ o, mass p v q r o*f o = ∑ s, raw p v q r s*f (outcome s) := by
    simp only [mass,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  rw [he,split_law p v q r (fun s => f (outcome s))]
  simp only [inflate_law]

theorem observe_opposite (x : Obs m) (b : Back m) :
    observe (Line.opposite x) b = opposite (observe x b) := by
  suffices base (Line.opposite x) b = change (base x b) by
    rw [observe,this,changed_outcome]; rfl
  refine Prod.ext (funext fun u => ?_) rfl
  obtain ⟨i,j⟩ := u
  by_cases h : j = center m
  · subst j
    simp only [base,change,mid_site,ite_true,Line.opposite,swapLast]
  simp only [base,change,if_neg h,other_site _ _ _ (i,j) h]

abbrev Errors (m : ℕ) := Axis m → Bool

def shifted (e : Errors m) (x : Obs m) : Obs m := (fun i => x.1 i ^^ e i,x.2)
def flips (r : ℝ) (e : Errors m) := ∏ i, bern r (e i)

theorem shifted_twice (e : Errors m) : Function.Involutive (shifted e) := by
  intro x
  refine Prod.ext (funext fun i => ?_) rfl
  exact (show ∀ a b : Bool, (a ^^ b ^^ b) = a by decide) _ _

theorem shifted_opposite (e : Errors m) (x : Obs m) :
    shifted e (Line.opposite x) = Line.opposite (shifted e x) := by
  refine Prod.ext (funext fun i => ?_) rfl
  exact (show ∀ a b : Bool, ((!a) ^^ b) = !(a ^^ b) by decide) _ _

end
end RenewalQEC.Distance.Surface.Square.Column
