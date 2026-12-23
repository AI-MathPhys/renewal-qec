import RenewalQEC.GCostCut
import RenewalQEC.GCostFloor
import RenewalQEC.GPaths

/-! # G.5. Piece comparisons on arbitrary nonempty intervals -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


def slice (x : ℕ → Symbol) (a n : ℕ) : Word n := fun i => x (a+i.val)

theorem slice_add (x : ℕ → Symbol) (a n k : ℕ) :
    slice x a (n+k) = Fin.append (slice x a n) (slice x (a+n) k) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [Fin.append_left,Fin.append_right,slice,Fin.val_castAdd,Fin.val_natAdd,add_assoc]

theorem cost_nn (v w q r : ℝ) (s : Word n) : 0 ≤ cost v w q r s :=
  sum_nonneg fun _ _ => sqrt_nonneg _

theorem cost_one (hv : Valid v q r) (hw : Valid w q r) (s : Word (n+1)) :
    cost v w q r s ≤ 1 := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (augment n).surjective s
  rw [cost_augment]
  exact cost_le_one hv hw x

theorem clean_cost (v w q r : ℝ) (s : Word (n+1)) (hx : ∀ i, (s i).1 = false)
    (hy : ∀ i : Fin n, (s i.succ).2 = flat 2 false) :
    cost v w q r s = cost v w q r (0 : Word (n+1)) := by
  have he : s = augment n ((s 0).2,0) := by
    funext i
    refine Prod.ext (hx i) ?_
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [augment,Equiv.coe_fn_mk,Fin.cons_succ]
      exact hy j
  have h0 : (0 : Word (n+1)) = augment n (0,0) := by
    funext i
    refine Prod.ext rfl ?_
    cases i using Fin.cases <;> simp [augment]
  rw [he,h0,cost_augment,cost_augment]

theorem bridge_range (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) : bridge q ∈ Set.Ioc (0:ℝ) 1 := by
  unfold bridge
  constructor <;> nlinarith [hq.1,hq.2,sq_nonneg (q-1/2)]

theorem cost_merge (hv : Valid v q 0) (hw : Valid w q 0)
    (x : ℕ → Symbol) (a : ℕ) {b c d e : ℕ}
    (hl : cost v w q 0 (slice x a (n+1))*0.15^b*bridge q^c ≤ cost v w q 0 (0 : Word (n+1)))
    (hr : cost v w q 0 (slice x (a+(n+1)) (k+1))*0.15^d*bridge q^e ≤
      cost v w q 0 (0 : Word (k+1))) :
    cost v w q 0 (slice x a (n+1+(k+1)))*0.15^(b+d)*bridge q^(c+e+1) ≤
      cost v w q 0 (0 : Word (n+1+(k+1))) := by
  have hp := (bridge_range hv.early).1
  rw [slice_add]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (cost_cut hv hw _ _) (by positivity)) (by positivity)) ?_
  refine le_trans ?_ (cost_glue hv hw _ _)
  have hn (s : Word (k+1)) : 0 ≤ cost v w q 0 s*0.15^d*bridge q^e :=
    mul_nonneg (mul_nonneg (cost_nn _ _ _ _ _) (by positivity)) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul hl hr (hn _) (cost_nn _ _ _ _ _)) hp.le)
  rw [pow_add,pow_succ,pow_add]
  ring

end
end RenewalQEC.Distance.Surface.Line
