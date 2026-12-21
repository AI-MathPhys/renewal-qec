import RenewalQEC.DistanceShared

/-! # F.2. Count pairs with an endpoint double fault by marking a site -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


theorem marked_sum (m : ℕ) (f : Boundary → ℝ) (g : Boundary → Bool) :
    (∑ z : EdgeVec m, ∑ i, if g (z i) then ∏ j, f (z j) else 0) =
    (2*(m:ℝ)+1) * (∑ x, if g x then f x else 0) * (∑ x, f x)^(2*m) := by
  rw [Finset.sum_comm,mul_assoc]
  have step (i : Places m) : (∑ z : EdgeVec m, if g (z i) then ∏ j, f (z j) else 0) =
      (∑ x, if g x then f x else 0) * (∑ x, f x)^(2*m) := by
    let F (j : Places m) (x : Boundary) := if j = i then (if g x then f x else 0) else f x
    calc
      _ = ∑ z : EdgeVec m, ∏ j, F j (z j) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_prod_erase _ (fun j => F j (z j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j => f (z j)) (Finset.mem_univ i)]
        have he : (∏ j ∈ Finset.univ.erase i, F j (z j)) = ∏ j ∈ Finset.univ.erase i, f (z j) :=
          Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
        rw [he]; simp [F,ite_mul]
      _ = _ := by
        rw [← Fintype.prod_sum]
        simpa using product_by_set {i} (fun j => ∑ x, F j x)
          (∑ x, if g x then f x else 0) (∑ x, f x)
          (by simp [F]) (by intro j hj; simp [F,show j ≠ i by simpa using hj])
  simp only [step,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; rfl

namespace Law
variable (P Q : Law K m p)

def u := Real.sqrt (P.c*Q.b) + Real.sqrt (P.b*Q.c)
def rho := Real.sqrt (P.a*Q.b) + Real.sqrt (P.b*Q.a) + P.u Q
def fee := 2 * (2*(m:ℝ)+1) * P.u Q * (P.rho Q)^(2*m)
def pairRoot (t : Bool) (x : Boundary) :=
  Real.sqrt (edgePair P.a P.b P.c x * edgePair Q.a Q.b Q.c (toggle t x))

def charge (z : EdgeVec m) (t : Bool) :=
  ∑ i, if anyDouble t (z i) then ∏ j, P.pairRoot Q t (z j) else 0

theorem charge_nn (z : EdgeVec m) (t : Bool) : 0 ≤ P.charge Q z t := by
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  · exact le_rfl

theorem charge_le_total (z : EdgeVec m) (hz : MixedEnds z) (t : Bool) :
    Real.sqrt (P.edgeWeight z * Q.edgeWeight (toggle t ∘ z)) ≤ P.charge Q z t := by
  obtain ⟨i,hi⟩ : ∃ i, anyDouble t (z i) = true := by
    cases t
    · exact hz.1
    · exact hz.2
  unfold charge
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
    if anyDouble t (z i) then ∏ j, P.pairRoot Q t (z j) else 0) (fun j _ => ?_) (Finset.mem_univ i))
  · dsimp only
    rw [if_pos hi,edgeWeight,edgeWeight,← Finset.prod_mul_distrib,Real.sqrt_prod]
    · exact le_rfl
    · intro j _
      simp only [Function.comp_apply,← P.edge_site,← Q.edge_site]
      exact mul_nonneg (P.prob_nn _) (Q.prob_nn _)
  · dsimp only
    split
    · exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    · exact le_rfl

theorem charge_sum : (∑ z, ∑ t, P.charge Q z t) = P.fee Q := by
  have h (t : Bool) : (∑ z, P.charge Q z t) =
      (2*(m:ℝ)+1) * P.u Q * P.rho Q ^ (2*m) := by
    unfold charge
    rw [marked_sum]
    congr 2
    · cases t <;> simp [Fintype.sum_prod_type,pairRoot,toggle,edgePair,anyDouble,u]
    · cases t <;> simp [Fintype.sum_prod_type,pairRoot,toggle,edgePair,rho,u] <;> ring
  rw [Finset.sum_comm,Fintype.sum_bool,h,h,fee]
  ring

theorem fee_symm : P.fee Q = Q.fee P := by simp [fee,rho,u,mul_comm,add_comm]

theorem common_excess {g : Row K m → Bool} (hg : P.tracks Q g) :
    risk P.tab (deterministicDecoder g) - bayesRisk P.tab ≤ P.fee Q := by
  classical
  refine (P.excess_le g).trans ?_
  rw [← P.charge_sum Q]
  let U := Finset.univ.image (boundaryHist (m := m) K)
  have he : ∑ x ∈ U, P.regretAt g x = ∑ x, P.regretAt g x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    by_cases h : 0 < P.regretAt g x
    · obtain ⟨z,rfl,_⟩ := P.competing Q hg h
      exact False.elim (hx (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
    · refine le_antisymm (le_of_not_gt h) ?_
      unfold regretAt
      split
      · exact Finset.prod_nonneg fun _ _ => P.prob_nn _
      · exact le_rfl
  rw [← he,Finset.sum_image (boundary_inj P.posK).injOn]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : 0 < P.regretAt g (boundaryHist K z)
  · obtain ⟨w,hw,hz,t,ht⟩ := P.competing Q hg h
    obtain rfl := boundary_inj P.posK hw
    exact ht.trans ((P.charge_le_total Q _ hz t).trans
      (Finset.single_le_sum (fun i _ => P.charge_nn Q _ i) (Finset.mem_univ t)))
  · exact (le_of_not_gt h).trans (Finset.sum_nonneg fun i _ => P.charge_nn Q _ i)

end Law

end
end RenewalQEC.Distance
