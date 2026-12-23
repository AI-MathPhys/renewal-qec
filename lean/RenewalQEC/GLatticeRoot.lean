import RenewalQEC.GLatticeMesh

/-! # G.4–G.5. Half-tilt norm comparison for the explicit fourth-power mesh -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

variable {c : Bool} {f g : Vec}

theorem root_mean (P : Split n r b true f) (Q : Split n r c true g) (h k : Mask 2)
    (hf : 0 ≤ f h) (hg : 0 ≤ g k) :
    √(f h)*√(g k) = ∑ j : Choices,
      ((P.weight j.1 * Q.weight j.2) * Surface.weight (1/2) P.scale Q.scale) *
        (√(vector (P.child j.1).val h) * √(vector (Q.child j.2).val k)) := by
  have hh := congrArg₂ (· * ·) (P.mean h) (Q.mean k)
  simp only [coord,if_true,sqrt_div hf,sqrt_div hg,div_mul_div_comm] at hh
  have hp := mul_pos (sqrt_pos.mpr P.pos) (sqrt_pos.mpr Q.pos)
  rw [(div_eq_iff hp.ne').mp hh.symm,Fintype.sum_prod_type,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Surface.weight,show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow,← sqrt_eq_rpow]
  ring

theorem grid_powered (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r) :
    (grid hn hv hw true).Powered v w q r := by
  intro i s h k
  exact root_mean (decompose hn hv true i.2.1 s) (decompose hn hw true i.2.2 (reverse s))
    h k (forward_nn hv s (vector_nn _) _) (forward_nn hw (reverse s) (vector_nn _) _)

theorem grid_low (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r)
    {a t : ℝ} (ha : 0 ≤ a) {z : State n r → ℝ} (hz : ∀ i, 0 < z i)
    (he : ∀ i, a*z i ≤ (grid hn hv hw false).graph.step t z i) : Low v w q r t a :=
  ⟨ha,State n r,Choices,inferInstance,inferInstance,inferInstance,grid hn hv hw false,z,
    grid_nodes hn hv hw false,grid_ordinary hn hv hw,hz,he⟩

theorem grid_high (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r)
    {a : ℝ} (ha : 0 ≤ a) {z : State n r → ℝ} (hz : ∀ i, 0 < z i)
    (he : ∀ i, (grid hn hv hw true).graph.step (1/2) z i ≤ a*z i) : High v w q r a :=
  ⟨ha,State n r,Choices,inferInstance,inferInstance,inferInstance,grid hn hv hw true,z,
    grid_nodes hn hv hw true,grid_starts hn hv hw true,grid_powered hn hv hw,hz,he⟩

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
