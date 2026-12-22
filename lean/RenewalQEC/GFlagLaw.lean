import RenewalQEC.GCoupling

/-! # G.5. Independent flags at any list of distinct bulk positions -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m n : ℕ} {p v w q r : ℝ}

theorem marginal_product {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (A : I → X → ℝ) (h : ∀ i, ∑ x, A i x = 1)
    (u : Fin n → I) (hu : Function.Injective u) (f : Fin n → X → ℝ) :
    ∑ x : I → X, (∏ i, A i (x i))*(∏ j, f j (x (u j))) =
      ∏ j, ∑ z, A (u j) z*f j z := by
  classical
  let e := extend u hu
  let g (i : I) (z : X) := Sum.elim (fun j => f j z) (fun _ => (1:ℝ)) (e.symm i)
  have hl (j : Fin n) (z : X) : g (e (.inl j)) z = f j z := by simp [g]
  have hr (j : Outside u) (z : X) : g (e (.inr j)) z = 1 := by simp [g]
  have he (x : I → X) : (∏ i, g i (x i)) = ∏ j, f j (x (u j)) := by
    rw [← e.prod_comp,Fintype.prod_sum_type]
    simp only [hl,hr,prod_const_one,mul_one]
    rfl
  simp only [← he,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => A i z*g i z),← e.prod_comp,Fintype.prod_sum_type]
  simp only [hl,hr,mul_one,h,prod_const_one]
  rfl

def flags (u : Fin n → Pos m) (s : Trial m) := fun j => flag (s.1 (u j))

theorem flag_atom (p v q r : ℝ) (u : Fin n → Pos m) (hu : Function.Injective u)
    (hb : ∀ j, (u j).2 ≠ center m) (b : Fin n → Bool) :
    (∑ s : Trial m, raw p v q r s * (if flags u s = b then 1 else 0)) =
      iidMass (bern (bulk p r)) b := by
  let f (j : Fin n) (z : Site 2) := if flag z = b j then (1:ℝ) else 0
  have he (s : Trial m) : (if flags u s = b then (1:ℝ) else 0) =
      ∏ j, f j (s.1 (u j)) := by
    split
    · rename_i h
      exact (prod_eq_one (fun j _ => if_pos (congrFun h j))).symm
    · rename_i h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
  have hn (i : Pos m) : ∑ z, localLaw p v r i z = 1 := by
    unfold localLaw; split <;> apply measured_one
  have hx : (∑ e : Early m → Bool, ∏ i, bern q (e i)) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Early m => bern q)]
    exact prod_eq_one fun _ _ => by simp [bern]
  rw [Fintype.sum_prod_type]
  simp only [he,raw,← sum_mul,← mul_sum,hx,mul_one]
  rw [marginal_product _ hn u hu f]
  refine prod_congr rfl fun j _ => ?_
  simp only [localLaw,if_neg (hb j)]
  simpa [f] using measured_flag p r (fun t => if t = b j then 1 else 0)

theorem flag_law (p v q r : ℝ) (u : Fin n → Pos m) (hu : Function.Injective u)
    (hb : ∀ j, (u j).2 ≠ center m) (f : (Fin n → Bool) → ℝ) :
    (∑ s : Trial m, raw p v q r s * f (flags u s)) =
      ∑ b, iidMass (bern (bulk p r)) b*f b := by
  simp_rw [← flag_atom p v q r u hu hb,sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n → Bool)))]
  simp

end
end RenewalQEC.Distance.Surface.Square
