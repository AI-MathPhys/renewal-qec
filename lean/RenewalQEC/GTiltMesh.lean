import RenewalQEC.GReadResult

/-! # G.4–G.5. A lower comparison at every tilt from one-sided coordinates -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

variable {I J : Type} [Fintype J] {v w q r t a b : ℝ} (M : Mesh I J)

structure Dominated (v w q r : ℝ) : Prop where
  left : ∀ i z h, M.A i z * ∑ j, M.d i z j * M.x (M.dest i z j) h ≤
    forward v q r z (M.x i) h
  right : ∀ i z h, M.B i z * ∑ j, M.d i z j * M.y (M.dest i z j) h ≤
    forward w q r (reverse z) (M.y i) h

theorem walk (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT)
    (hs : M.Nodes v w r) (hd : Dominated M v w q r) (n : ℕ) (i : I) :
    M.graph.walk t n i ≤ M.input n v w q r t i := by
  induction n generalizing i with
  | zero =>
    rw [Graph.walk,Mesh.input,value_zero]
    exact (le_min (hs.sumX i) (hs.sumY i)).trans
      (between ht (sum_nonneg fun h _ => M.left i h) (sum_nonneg fun h _ => M.right i h)).1
  | succ n ih =>
    rw [Graph.walk]
    refine (M.graph.monotone t ih i).trans ?_
    rw [Mesh.action,Mesh.input,value_next]
    refine sum_le_sum fun z _ => ?_
    refine le_trans ?_ (value_mono hv hw ht n ?_ ?_ (hd.left i z) (hd.right i z))
    · exact lower_scaled hv hw ht (M.nn i z)
        (fun j => M.left (M.dest i z j)) (fun j => M.right (M.dest i z j))
        (M.posA i z).le (M.posB i z).le (fun _ => rfl) (fun _ => rfl) n
    · exact fun u => mul_nonneg (M.posA i z).le
        (sum_nonneg fun j _ => mul_nonneg (M.nn i z j) (M.left _ u))
    exact fun u => mul_nonneg (M.posB i z).le
      (sum_nonneg fun j _ => mul_nonneg (M.nn i z j) (M.right _ u))

theorem normalized (hv : Valid v q r) (hw : Valid w q r)
    (hs : M.Nodes v w r) (hd : Dominated M v w q r)
    (ha : L v v q r (1/2) ≤ a) (hb : L w w q r (1/2) ≤ b) (ht : t ∈ rangeT) :
    M.graph.normalizedRate a b t ≤ ratio v w q r t := by
  refine div_le_div₀ (exp_pos _).le ?_ (Graph.positive_weight (exp_pos _) (exp_pos _) t)
    (power_mono (exp_pos _).le (exp_pos _).le ha hb ht)
  obtain ⟨C,hC,hh⟩ := below_input hv hw ht
  refine M.graph.radius_le ⟨(exp_pos _).le,C,hC,fun n i => ?_⟩
  exact (walk M hv hw ht hs hd n i).trans
    (hh _ _ _ _ (M.left i) (M.right i) (hs.domX i) (hs.domY i))


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
