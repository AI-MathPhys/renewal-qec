import RenewalQEC.GGridMesh

/-! # G.4. Iterating the bounds on the exact finite-horizon functions -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Mesh
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
variable {v w q r t u a b c : ℝ}
variable (M : Mesh I J)

omit [Fintype I] [Nonempty I] in
theorem lower_walk (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT)
    (hs : M.Nodes v w r) (hd : M.Ordinary v w q r) (n : ℕ) (i : I) :
    M.graph.walk t n i ≤ M.input n v w q r t i := by
  induction n generalizing i with
  | zero =>
    rw [Graph.walk,input,value_zero]
    exact (le_min (hs.sumX i) (hs.sumY i)).trans
      (between ht (sum_nonneg fun h _ => M.left i h) (sum_nonneg fun h _ => M.right i h)).1
  | succ n ih =>
    rw [Graph.walk]
    refine (M.graph.monotone t ih i).trans ?_
    rw [action,input,value_next]
    exact sum_le_sum fun z _ => lower_scaled hv hw ht (M.nn i z)
      (fun j => M.left (M.dest i z j)) (fun j => M.right (M.dest i z j))
      (M.posA i z).le (M.posB i z).le (hd.x i z) (hd.y i z) n

omit [Fintype I] [Nonempty I] in
theorem upper_walk (hv : Valid v q r) (hw : Valid w q r)
    (hs : M.Nodes v w r) (hd : M.Powered v w q r) (n : ℕ) (i : I) :
    M.input n v w q r (1/2) i ≤ 4*M.graph.walk (1/2) n i := by
  have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
  induction n generalizing i with
  | zero =>
    rw [Graph.walk,input,value_zero,mul_one]
    have hu (x : Vec) (a : ℝ) (b : Bool) (h : ∀ k, x k ≤ unitRow a r b k) : ∑ k, x k ≤ 4 := by
      have he : Fintype.card (Mask 2) = 4 := by simp [Mask]
      refine le_trans (sum_le_sum (fun k _ => (h k).trans
        (show unitRow a r b k ≤ 1 by unfold unitRow; split <;> norm_num))) ?_
      simp [he]
    have hx := hu _ _ _ (hs.domX i)
    have hy := hu _ _ _ (hs.domY i)
    refine (between ht (sum_nonneg fun h _ => M.left i h)
      (sum_nonneg fun h _ => M.right i h)).2.trans ?_
    linarith
  | succ n ih =>
    rw [Graph.walk,← Graph.linear]
    refine le_trans ?_ (M.graph.monotone (1/2) ih i)
    rw [action,input,value_next]
    refine sum_le_sum fun z _ => ?_
    exact interpolate_upper hv hw (fun j => mul_nonneg (M.nn i z j)
      (Graph.positive_weight (M.posA i z) (M.posB i z) (1/2)).le)
      (forward_nn hv _ (M.left i)) (forward_nn hw _ (M.right i))
      (fun j => M.left (M.dest i z j)) (fun j => M.right (M.dest i z j)) (hd i z) n

end
end RenewalQEC.Distance.Surface.Line.Grid.Mesh
