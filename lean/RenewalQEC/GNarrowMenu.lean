import RenewalQEC.GNarrowMesh

/-! # G.2. A single syndrome rule with bounded normalized risk at all nodes -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

variable {m N : ℕ}

theorem menu (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1)) (hN : 0 < N)
    (hu : (N:ℝ)^2 ≤ 4*widthD m) {C : ℝ} (hC : 0<C) (h : Uniform C) :
    ∃ g : Row 2 m → Bool, ∀ i : Fin (N+1),
      let P := model.law hd (interiorJ (node_mem hN i))
      √((2:ℝ)*m+2)*((risk P.tab (deterministicDecoder g)-bayesRisk P.tab)/P.base^(2*m+1))
        ≤ (2*C)*(2/(1-geometric)) := by
  let P := fun (i : Fin (N+1)) => model.law hd (interiorJ (node_mem hN i))
  obtain ⟨g,hg⟩ := finite_rule P
  refine ⟨g,fun i => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hg i) (sqrt_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_sum hN hu i) (by positivity : 0 ≤ 2*C))
  rw [mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase i))
    (fun j _ _ => by unfold decay; positivity))
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum,Fintype.sum_bool,mul_assoc,two_mul (C*_)]
  have heq : ((↑(2*m+1):ℝ)+1) = 2*m+2 := by push_cast; ring
  have hh (s : Bool) := h (node N i) (node_mem hN i) (node N j) (node_mem hN j) s (2*m+1)
  simp only [heq] at hh
  exact add_le_add (hh true) (hh false)

end
end RenewalQEC.Distance.Narrow
