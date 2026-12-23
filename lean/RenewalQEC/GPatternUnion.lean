import RenewalQEC.GPatternCover

/-! # G.5. Weighted union bound for the actual P9 sum, without a multiplicity for row shifts -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

variable {I : Type} [Fintype I] {a b : I → Pattern m} {x : I → Errors m}

theorem union_root (h : Params p v q r) (hc : Covers a b x) (o : Face m)
    (s t : ContactBits m) (u : Errors m) :
    √(E p q r o.1 (o.2,s)*E p q r o.1 (o.2+u,s+t)) ≤
      ∑ i, if u = x i then √(marked p q r (a i) o s*marked p q r (b i) (slide u o) (s+t)) else 0 := by
  let R := E p q r o.1 (o.2,s)*E p q r o.1 (o.2+u,s+t)
  have hn : 0 ≤ R := mul_nonneg (E_nn h _ _) (E_nn h _ _)
  rcases hn.eq_or_lt with hz|hp
  · change √R ≤ _
    rw [← hz,sqrt_zero]
    exact sum_nonneg fun _ _ => ite_nonneg (sqrt_nonneg _) le_rfl
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr hp)
  change √R*√R ≤ _
  rw [← sq,sq_sqrt hn,mul_sum]
  refine (union_product h hc o s t u).trans (sum_le_sum fun i _ => ?_)
  rw [mul_ite,mul_zero]
  split
  · have ha := marked_nn h (a i) o s
    have hb := marked_nn h (b i) (slide u o) (s+t)
    have he := mul_le_mul (mark_le h (a i) o s) (mark_le h (b i) (slide u o) (s+t))
      hb (E_nn h _ _)
    exact (sq_sqrt (mul_nonneg ha hb)).symm.le.trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt he) (sqrt_nonneg _))
  exact le_rfl

theorem A_order (p q r : ℝ) (u : Errors m) (t : ContactBits m) :
    A p q r (u,t) =
      ∑ s, ∑ o : Face m, √(E p q r o.1 (o.2,s)*E p q r o.1 (o.2+u,s+t)) := by
  unfold A Surface.exterior
  conv_lhs =>
    enter [2,y]
    rw [Fintype.sum_prod_type,sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  rfl

theorem A_bound (h : Params p v q r) (hc : Covers a b x) (u : Errors m) (t : ContactBits m) :
    A p q r (u,t) ≤ ∑ i, if u = x i then markedA p q r (a i) (b i) u t else 0 := by
  rw [A_order]
  refine (sum_le_sum fun s _ => sum_le_sum fun o _ => union_root h hc o s t u).trans_eq ?_
  conv_lhs =>
    enter [2,s]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : u = x i <;> simp [hi,markedA]

theorem covered_P9 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (hc : Covers a b x) :
    H m p v w q r (1/2) ≤ ∑ i, ∑ t, markedA p q r (a i) (b i) (x i) t * J v w q (x i,t) := by
  refine (physical_P9 h hw hq m).trans ?_
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun u _ => sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_right (A_bound h hc u t) (show 0 ≤ J v w q (u,t) from
      sum_nonneg fun _ _ => sqrt_nonneg _)).trans_eq ?_
  simp only [sum_mul,ite_mul,zero_mul]
  conv_lhs =>
    enter [2,u]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]

end
end RenewalQEC.Distance.Surface.Square.Column
