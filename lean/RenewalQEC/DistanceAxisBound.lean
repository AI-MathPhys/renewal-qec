import RenewalQEC.DistanceInterior
import RenewalQEC.DistanceMarked

/-! # F.3. Bounding the oracle's loss on the endpoint alphabet -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


abbrev BitVecAt (m : ℕ) := Places m → Bool

def subsetsOf (m : ℕ) : BitVecAt m ≃ Finset (Places m) where
  toFun := bits
  invFun R i := decide (i ∈ R)
  left_inv t := by funext i; simp [bits]
  right_inv R := by ext i; simp [bits]

theorem sum_maj (m : ℕ) (p a : ℝ) :
    (∑ t : BitVecAt m, if m < (bits t).card then p^(bits t).card * a^(2*m+1-(bits t).card)
        else 0) = majSum m p a :=
  (subsetsOf m).sum_comp (fun R => if m < R.card then p^R.card*a^(2*m+1-R.card) else 0)

theorem pair_sqrt_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ b+c) : a ≤ Real.sqrt (a*b) + Real.sqrt (a*c) := by
  by_cases hx : a ≤ b
  · exact ((min_eq_left hx).ge.trans (min_le_root ha hb)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  by_cases hy : a ≤ c
  · exact ((min_eq_left hy).ge.trans (min_le_root ha hc)).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  exact h.trans (add_le_add ((min_eq_right (le_of_not_ge hx)).ge.trans (min_le_root ha hb))
    ((min_eq_right (le_of_not_ge hy)).ge.trans (min_le_root ha hc)))

namespace Law
variable (P : Law K m p)

theorem mixed_oracle (z : EdgeVec m) (hz : MixedEnds z) :
    P.loss P.opt (boundaryHist K z) ≤ ∑ t, P.charge P z t := by
  let x := boundaryHist K z
  by_cases he : P.opt (clean x) = label x
  · rw [loss,if_pos he]
    exact Finset.sum_nonneg fun _ _ => P.charge_nn P _ _
  have hn : ¬ ∃ a, ∀ i, z i = (a,a) := by
    rintro ⟨a,ha⟩
    have hg : x = fun _ => boundaryWord K (a,a) := funext fun i => congrArg (boundaryWord K) (ha i)
    apply he
    rw [hg,P.constant_opt]
    change false = (a ^^ a)
    simp
  have hu := (P.same_low x).trans (le_of_not_gt (fun h => he (P.opt_right x h)))
  unfold x at hu
  rw [P.edge_mass,P.edge_flip z hn] at hu
  rw [loss,if_neg he,P.edge_mass,Fintype.sum_bool,add_comm]
  exact (pair_sqrt_bound (P.edge_pos _).le (P.edge_pos _).le (P.edge_pos _).le hu).trans
    (add_le_add (P.charge_le_total P z hz false) (P.charge_le_total P z hz true))

theorem boundary_oracle :
    P.boundaryLoss P.opt ≤ 2*majSum m P.b P.a + P.fee P := by
  classical
  let f (z : EdgeVec m) := P.loss P.opt (boundaryHist K z)
  let g (v : Bool × BitVecAt m) := axis v.1 ∘ v.2
  let U := Finset.univ.image g
  have ha : (∑ z ∈ U, f z) ≤ 2*majSum m P.b P.a := by
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => P.loss_nn _ _)).trans_eq ?_
    rw [Fintype.sum_prod_type]
    have h (u : Bool) : (∑ t, f (g (u,t))) = majSum m P.b P.a := by
      rw [← sum_maj]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he := P.axis_error u t
      unfold f g loss
      dsimp only
      by_cases ht : m < (bits t).card
      · rw [if_neg (he.mpr ht),if_pos ht,P.edge_mass,P.axis_mass]
      · rw [if_pos (not_ne_iff.mp (mt he.mp ht)),if_neg ht]
    rw [Fintype.sum_bool,h,h,two_mul]
  rw [← P.charge_sum P]
  refine le_trans ?_ (add_le_add ha (le_refl (∑ z, ∑ t, P.charge P z t)))
  rw [show U = Finset.univ.filter (fun z => z ∈ U) by ext; simp,Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : z ∈ U
  · rw [if_pos h]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => P.charge_nn _ _ _)
  · rw [if_neg h,zero_add]
    apply P.mixed_oracle
    by_contra hn
    obtain ⟨u,t,rfl⟩ := axis_rep ((free_not_mixed z).mpr hn)
    exact h (Finset.mem_image_of_mem g (Finset.mem_univ (u,t)))

end Law

end
end RenewalQEC.Distance
