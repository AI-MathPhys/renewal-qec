import RenewalQEC.GMenuVariance
import RenewalQEC.GBlock

/-! # G.5. A weighted Chernoff lower bound for an arbitrary finite menu -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset SuppG
variable {I : Type} [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] {a b : ∀ i, X i → ℝ} {t B C : ℝ}

def objective (a b : ∀ i, X i → ℝ) (B C : ℝ) :=
  normalized (fun u => ∑ i, log (shared (a i) (b i) u)) B C

omit [DecidableEq I] in
theorem objective_slope (h : ∀ i, 0 < shared (a i) (b i) t) :
    HasDerivAt (objective a b B C)
      ((C-B)+∑ i, mean (law (a i) (b i) t) (score (a i) (b i))) t := by
  have hh : HasDerivAt (fun u => ∑ i, log (shared (a i) (b i) u))
      (∑ i, mean (law (a i) (b i) t) (score (a i) (b i))) t :=
    HasDerivAt.fun_sum (fun i _ => log_slope (h i))
  have h1 := (hasDerivAt_id' t).mul_const B
  have h2 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const C
  convert (hh.sub h1).sub h2 using 1
  ring

omit [DecidableEq I] in
theorem product_factors (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (hs : ∀ i x, 0 < a i x ↔ 0 < b i x) (h : ∀ i, 0 < shared (a i) (b i) t) :
    Tilt (fun z => exp (-B)*product a z) (fun z => exp (-C)*product b z)
      (product fun i => law (a i) (b i) t)
      (fun z => (C-B)+∑ i, score (a i) (b i) (z i)) (exp (objective a b B C t)) t := by
  have hf i := factors (ha i) (hb i) (hs i) (h i)
  have hz : exp (∑ i, log (shared (a i) (b i) t)) = ∏ i, shared (a i) (b i) t := by
    rw [exp_sum]
    exact prod_congr rfl fun i _ => exp_log (h i)
  have he (z : ∀ i, X i) (d : ℝ) :
      (∏ i, shared (a i) (b i) t * law (a i) (b i) t (z i) *
        exp (d*score (a i) (b i) (z i))) =
        exp (∑ i, log (shared (a i) (b i) t)) *
          product (fun i => law (a i) (b i) t) z *
          exp (d*∑ i, score (a i) (b i) (z i)) := by
    rw [hz,mul_sum,exp_sum,prod_mul_distrib,prod_mul_distrib]
    rfl
  have hu (L d : ℝ) (hd : L = t*B+(1-t)*C-d*(C-B)) (z : ∀ i, X i) :
      exp (-L)*(∏ i, shared (a i) (b i) t * law (a i) (b i) t (z i) *
        exp (d*score (a i) (b i) (z i))) =
      exp (objective a b B C t)*product (fun i => law (a i) (b i) t) z *
        exp (d*((C-B)+∑ i, score (a i) (b i) (z i))) := by
    have alg (xa xb u : ℝ) : exp (-L)*(exp xa*u*exp (d*xb)) =
        exp (xa-t*B-(1-t)*C)*u*exp (d*((C-B)+xb)) := by
      rw [mul_right_comm (exp xa),← exp_add,← mul_assoc,← exp_add,
        mul_right_comm (exp (xa-_ - _)),← exp_add,hd]
      ring_nf
    rw [he]
    exact alg _ _ _
  refine ⟨exp_pos _,?_,?_⟩ <;> intro z
  · refine Eq.trans ?_ (hu B (1-t) (by ring) z)
    exact congrArg (exp (-B)*·) (prod_congr rfl fun i _ => (hf i).left (z i))
  · refine Eq.trans ?_ (hu C (-t) (by ring) z)
    exact congrArg (exp (-C)*·) (prod_congr rfl fun i _ => (hf i).right (z i))

end
end RenewalQEC.Distance.Surface.Match
