import RenewalQEC.GPinCost

/-! # G.5. A posterior union bound without dividing by the probabilities of null records -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

variable {I : Type} [Fintype I] {a b : I → Pattern m} {x : I → Errors m}

def Covers (a b : I → Pattern m) (x : I → Errors m) :=
  ∀ z y : Ext m, fixed z = fixed y →
    ∃ i, (delta y).1 = (delta z).1+x i ∧ selected (a i) z = 1 ∧ selected (b i) y = 1

omit [Fintype I] in
theorem covered_here (hc : Covers a b x) (o : Face m) (s t : ContactBits m) (u : Errors m)
    {z y : Ext m} (hz : (fixed z,delta z) = (o.1,o.2,s))
    (hy : (fixed y,delta y) = (o.1,(o.2+u),s+t)) :
    ∃ i, u = x i ∧ selected (a i) z = 1 ∧ selected (b i) y = 1 := by
  obtain ⟨hz1,hz2⟩ := Prod.mk.inj hz
  obtain ⟨hy1,hy2⟩ := Prod.mk.inj hy
  obtain ⟨i,he,ha,hb⟩ := hc z y (hz1.trans hy1.symm)
  rw [hz2,hy2] at he
  exact ⟨i,add_left_cancel he,ha,hb⟩

def restricted (p q r : ℝ) (o : Face m) (s : ContactBits m) (z : Ext m) :=
  if (fixed z,delta z) = (o.1,o.2,s) then outside p q r z else 0

theorem restricted_nn (h : Params p v q r) (o : Face m) (s : ContactBits m) (z : Ext m) :
    0 ≤ restricted p q r o s z := ite_nonneg (outside_nn h z) le_rfl

theorem restricted_sum (p q r : ℝ) (o : Face m) (s : ContactBits m) :
    ∑ z, restricted p q r o s z = E p q r o.1 (o.2,s) := rfl

theorem restricted_mark (p q r : ℝ) (a : Pattern m) (o : Face m) (s : ContactBits m) :
    ∑ z, restricted p q r o s z*selected a z = marked p q r a o s := by
  simp only [restricted,ite_mul,zero_mul,marked,bill,pinned]

theorem mark_le (h : Params p v q r) (a : Pattern m) (o : Face m) (s : ContactBits m) :
    marked p q r a o s ≤ E p q r o.1 (o.2,s) := by
  rw [← restricted_mark,← restricted_sum p q r o s]
  exact sum_le_sum fun _ _ => mul_le_of_le_one_right (restricted_nn h _ _ _) (selected_bounds _ _).2

theorem union_product (h : Params p v q r) (hc : Covers a b x) (o : Face m)
    (s t : ContactBits m) (u : Errors m) :
    E p q r o.1 (o.2,s)*E p q r o.1 (o.2+u,s+t) ≤
    ∑ i, if u = x i then marked p q r (a i) o s*marked p q r (b i) (slide u o) (s+t) else 0 := by
  rw [← restricted_sum p q r o s]
  change _ * E p q r (slide u o).1 ((slide u o).2,s+t) ≤ _
  rw [← restricted_sum p q r (slide u o) (s+t),sum_mul_sum]
  let A (z : Ext m) := restricted p q r o s z
  let D (y : Ext m) := restricted p q r (slide u o) (s+t) y
  let f (i : I) (z y : Ext m) := if u = x i then
    A z*selected (a i) z*(D y*selected (b i) y) else 0
  have he (i : I) : ∑ z, ∑ y, f i z y =
      if u = x i then marked p q r (a i) o s*marked p q r (b i) (slide u o) (s+t) else 0 := by
    by_cases hi : u = x i
    · simp only [f,if_pos hi,A,D,← mul_sum,← sum_mul,restricted_mark]
    simp [f,hi]
  simp only [← he]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hn (i : I) (_ : i ∈ univ) : 0 ≤ f i z y := ite_nonneg
    (mul_nonneg (mul_nonneg (restricted_nn h _ _ _) (selected_bounds _ _).1)
      (mul_nonneg (restricted_nn h _ _ _) (selected_bounds _ _).1)) le_rfl
  by_cases hz : (fixed z,delta z) = (o.1,o.2,s)
  · by_cases hy : (fixed y,delta y) = (o.1,o.2+u,s+t)
    · obtain ⟨i,hi,ha,hb⟩ := covered_here hc o s t u hz hy
      refine le_trans (le_of_eq ?_) (single_le_sum hn (mem_univ i))
      simp only [f,if_pos hi,ha,hb,mul_one,A,D]
    rw [show restricted p q r (slide u o) (s+t) y = 0 from if_neg hy,mul_zero]
    exact sum_nonneg hn
  rw [show restricted p q r o s z = 0 from if_neg hz,zero_mul]
  exact sum_nonneg hn

end
end RenewalQEC.Distance.Surface.Square.Column
