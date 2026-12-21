import RenewalQEC.DistanceClassPenalty

/-! # F.2. Charge the opposite winning class to the two marked shifts -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
variable {K m n : ℕ} {p : ℝ}

namespace Law
variable (P Q : Law K m p)


def costAt (y : Row K m) (x : Pattern K m) :=
  if P.opt y = Q.opt y then 0 else ∑ z, Real.sqrt (P.winner y x * Q.winner y z)

theorem winner_nn (y : Row K m) (x : Pattern K m) : 0 ≤ P.winner y x := by
  unfold winner
  split
  · exact Finset.prod_nonneg fun _ _ => P.prob_nn _
  · exact le_rfl

theorem cost_nn (y : Row K m) (x : Pattern K m) : 0 ≤ P.costAt Q y x := by
  unfold costAt
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem cost_sum : (∑ y, P.damage Q y) ≤ ∑ x, P.costAt Q (clean x) x := by
  calc
    _ ≤ ∑ y, ∑ x, P.costAt Q y x := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases e : P.opt y = Q.opt y
      · simp [damage,costAt,e]
      simp only [damage,costAt,if_neg e,P.full_mass,Q.full_mass]
      exact hidden_root (P.winner y) (Q.winner y) (P.winner_nn y) (Q.winner_nn y)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Fintype.sum_eq_single (clean x) fun y hy => ?_
      simp [costAt,winner,Ne.symm hy]

theorem live_winner (y : Row K m) (x : Pattern K m) (h : 0 < P.winner y x) :
    clean x = y ∧ label x = P.opt y ∧ (∀ i, live (x i)) ∧ P.winner y x = iidMass P.prob x := by
  unfold winner at *
  split at h
  · rename_i hx
    exact ⟨hx.1,hx.2,(P.mass_pos x).mp h,if_pos hx⟩
  · exact False.elim (lt_irrefl _ h)

theorem cost_disputed (x : Pattern K m) (h : 0 < P.costAt Q (clean x) x) :
    ∃ z, x = boundaryHist K z ∧ MixedEnds z ∧
      P.costAt Q (clean x) x ≤ ∑ t, P.charge Q z t := by
  classical
  have hd : P.opt (clean x) ≠ Q.opt (clean x) := by
    intro he; simp [costAt,he] at h
  have hp : 0 < P.winner (clean x) x := (P.winner_nn _ _).lt_of_ne fun he => by
    simp [costAt,← he] at h
  obtain ⟨_,hl,hx,hw⟩ := P.live_winner _ _ hp
  obtain ⟨z,hz,hm⟩ := P.disputed Q hx hd
  refine ⟨z,hz,hm,?_⟩
  let f := fun t => boundaryHist K (toggle t ∘ z)
  let g := fun u => Real.sqrt (P.winner (clean x) x * Q.winner (clean x) u)
  have hg : P.costAt Q (clean x) x = ∑ u ∈ Finset.univ.image f, g u := by
    rw [costAt,if_neg hd]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    have hh : Q.winner (clean x) u = 0 := by
      by_contra hn
      obtain ⟨hy,hb,hv,_⟩ := Q.live_winner _ _ ((Q.winner_nn _ _).lt_of_ne (Ne.symm hn))
      obtain ⟨v,rfl,_⟩ := P.disputed Q hv (by rw [hy]; exact hd)
      have he := hy.trans (congrArg clean hz)
      obtain ⟨t,rfl⟩ := opposite_edges P.posK he.symm (by rw [hb,← hz,hl]; exact Ne.symm hd)
      exact hu (Finset.mem_image_of_mem f (Finset.mem_univ t))
    simp [g,hh]
  rw [hg]
  have hi : Function.Injective f := by
    intro i j hij
    have he := congrFun (boundary_inj P.posK hij) 0
    simp only [Function.comp_apply] at he
    generalize z 0 = a at he
    rcases a with ⟨_|_,_|_⟩ <;> cases i <;> cases j <;> first | rfl | simp [toggle] at he
  rw [Finset.sum_image hi.injOn]
  refine Finset.sum_le_sum fun t _ => ?_
  have hq : Q.winner (clean x) (f t) ≤ Q.edgeWeight (toggle t ∘ z) := by
    rw [← Q.edge_mass]
    unfold winner
    split
    · exact le_rfl
    · exact (Q.edge_pos _).le.trans (Q.edge_mass _).ge
  refine le_trans ?_ (P.charge_le_total Q z hm t)
  unfold g
  rw [hw,show iidMass P.prob x = P.edgeWeight z by rw [hz,P.edge_mass]]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq (P.edge_pos _).le)

theorem damage_sum : (∑ y, P.damage Q y) ≤ P.fee Q := by
  classical
  refine (P.cost_sum Q).trans ?_
  rw [← P.charge_sum Q]
  let U := Finset.univ.image (boundaryHist (m := m) K)
  have he : (∑ x ∈ U, P.costAt Q (clean x) x) = ∑ x, P.costAt Q (clean x) x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    by_cases h : 0 < P.costAt Q (clean x) x
    · obtain ⟨z,rfl,_⟩ := P.cost_disputed Q x h
      exact False.elim (hx (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
    exact le_antisymm (le_of_not_gt h) (P.cost_nn Q _ _)
  rw [← he,Finset.sum_image (boundary_inj P.posK).injOn]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : 0 < P.costAt Q (clean (boundaryHist K z)) (boundaryHist K z)
  · obtain ⟨w,hw,_,ht⟩ := P.cost_disputed Q _ h
    obtain rfl := boundary_inj P.posK hw
    exact ht
  · exact (le_of_not_gt h).trans (Finset.sum_nonneg fun i _ => P.charge_nn Q _ i)

end Law
end
end RenewalQEC.Distance
