import RenewalQEC.GGridIterate

/-! # G.4. From interpolated positive walks to the actual line limit -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Mesh
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
variable {v w q r t u a b c : ℝ}
variable (M : Mesh I J)

omit [Fintype I] [Nonempty I] in
theorem lower_limit (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT)
    (hs : M.Nodes v w r) (hd : M.Ordinary v w q r) :
    M.graph.radius t ≤ L v w q r t := by
  obtain ⟨C,hC,hh⟩ := below_input hv hw ht
  refine M.graph.radius_le ⟨(exp_pos _).le,C,hC,fun n i => ?_⟩
  exact (M.lower_walk hv hw ht hs hd n i).trans
    (hh _ _ _ _ (M.left i) (M.right i) (hs.domX i) (hs.domY i))

theorem power_compare (ha : 0 < a) (hb : 0 ≤ b) (h : ∀ n : ℕ, a^n ≤ c*b^n) : a ≤ b := by
  by_contra! he
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb ha.le)
    ((div_lt_one ha).mpr he)
  obtain ⟨n,hx⟩ := ((hu.const_mul c).eventually_lt_const (show c*0 < 1 by simp)).exists
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos ha n),one_mul] at hx
  exact hx.not_ge (h n)

theorem upper_limit (hv : Valid v q r) (hw : Valid w q r)
    (hs : M.Nodes v w r) (hi : M.Starts v w r) (hd : M.Powered v w q r) :
    L v w q r (1/2) ≤ M.graph.radius (1/2) := by
  have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
  have hl : 0 < L v w q r (1/2) := exp_pos _
  refine le_csInf (M.graph.inhabited_bounds _) ?_
  rintro a ⟨ha,C,_,he⟩
  refine power_compare (c := (4*(1-q)^2 * (8*C))/L v w q r (1/2)) hl ha (fun n => ?_)
  have hh (b : Bool) : value n v w q r (1/2) (unitRow v r b) (unitRow w r (!b)) ≤
      4*(C*a^n) := by
    obtain ⟨i,hx,hy⟩ := hi b
    rw [← hx,← hy]
    exact (M.upper_walk hv hw hs hd n i).trans (mul_le_mul_of_nonneg_left (he n i) (by norm_num))
  have hu := (above_input hv hw ht n).trans (sum_le_sum (s := univ) (fun b _ => hh b))
  simp only [Fintype.sum_bool] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀' hl]
  refine (horizon hv hw ht n).2.trans ?_
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*(1-q)^2)).trans_eq (by ring)

omit [Fintype I] [Nonempty I] in
theorem lower_normalized (hv : Valid v q r) (hw : Valid w q r)
    (hs : M.Nodes v w r) (hd : M.Ordinary v w q r)
    (hb : L v v q r (1/2) ≤ b) (hc : L w w q r (1/2) ≤ c) (ht : t ∈ rangeT) :
    M.graph.normalizedRate b c t ≤ ratio v w q r t :=
  div_le_div₀ (exp_pos _).le (M.lower_limit hv hw ht hs hd)
    (Graph.positive_weight (exp_pos _) (exp_pos _) t)
    (power_mono (exp_pos _).le (exp_pos _).le hb hc ht)

end
end RenewalQEC.Distance.Surface.Line.Grid.Mesh
