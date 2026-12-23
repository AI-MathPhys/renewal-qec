import RenewalQEC.GForwardStart

/-! # G.4. Exponential envelopes for every finite horizon -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ}
variable {v w q r t u a b c : ℝ}

theorem horizon (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) (n : ℕ) :
    4*q^2*H (n+1) v w q r t ≤ L v w q r t * L v w q r t ^ n ∧
    L v w q r t * L v w q r t ^ n ≤ 4*(1-q)^2*H (n+1) v w q r t := by
  have hp : (0:ℝ) < (↑(n+1:ℕ):ℝ) := by positivity
  have hq := hv.early.1
  have hr : 0 < 1-q := by linarith [hv.early.2]
  have hh := H_pos hv hw (n+1) t
  obtain ⟨ha,hb⟩ := (slope_limit hv hw ht).2 (n+1) (by omega)
  have he : L v w q r t * L v w q r t ^ n =
      exp (slope v w q r t * (↑(n+1:ℕ):ℝ)) := by
    rw [mul_comm,← pow_succ,L,← exp_nat_mul,mul_comm]
  rw [he]
  have hl := exp_le_exp.mpr ((div_le_iff₀ hp).mp ha)
  have hu := exp_le_exp.mpr ((le_div_iff₀ hp).mp hb)
  rw [exp_add,exp_log hh,exp_log (by positivity),mul_comm (H _ _ _ _ _ _)] at hl
  rw [exp_add,exp_log hh,exp_log (by positivity),mul_comm (H _ _ _ _ _ _)] at hu
  exact ⟨hl,hu⟩

theorem unit_nn (v r : ℝ) (b : Bool) (i : Mask 2) : 0 ≤ unitRow v r b i :=
  ite_nonneg zero_le_one le_rfl

theorem below_input (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (b : Bool) (x y : Vec),
      (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ i, x i ≤ unitRow v r b i) → (∀ i, y i ≤ unitRow w r (!b) i) →
      value n v w q r t x y ≤ C * L v w q r t ^ n := by
  obtain ⟨A,hA,ha⟩ := compare_initial hv
  obtain ⟨B,hB,hb⟩ := compare_initial hw
  have hq := hv.early.1
  have hl : 0 < L v w q r t := exp_pos _
  have hp := Graph.positive_weight hA hB t
  refine ⟨Surface.weight t A B * (L v w q r t / (4*q^2)),by positivity,?_⟩
  intro n d x y hx hy h1 h2
  have hu := value_mono hv hw ht n hx hy (x' := fun i => A * initial v r d i)
    (y' := fun i => B * initial w r (!d) i) (fun i => (h1 i).trans (ha d i).2.2)
    (fun i => (h2 i).trans (hb (!d) i).2.2)
  rw [value_scale hv hw t n (initial_nn hv _) (initial_nn hw _) hA.le hB.le] at hu
  refine hu.trans ?_
  rw [mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have he := (horizon hv hw ht n).1
  rw [start_sum hv hw ht] at he
  refine le_trans ?_ ((le_div_iff₀' (by positivity : 0 < 4*q^2)).mpr he)
  exact single_le_sum (fun b _ => value_nn hv hw n t (initial_nn hv b) (initial_nn hw (!b)))
    (mem_univ d)

theorem above_input (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) (n : ℕ) :
    H (n+1) v w q r t ≤
      ∑ b : Bool, value n v w q r t (unitRow v r b) (unitRow w r (!b)) := by
  obtain ⟨_,_,ha⟩ := compare_initial hv
  obtain ⟨_,_,hb⟩ := compare_initial hw
  rw [start_sum hv hw ht]
  exact sum_le_sum fun b _ => value_mono hv hw ht n (initial_nn hv _) (initial_nn hw _)
    (fun i => (ha b i).2.1) (fun i => (hb (!b) i).2.1)

end
end RenewalQEC.Distance.Surface.Line.Grid
