import RenewalQEC.DistanceUniform

/-! # F.2. Equal-prior decoding on the exact repetition-code table

We charge both laws to a single sum over the records where they differ.
This implements the rule using the full class masses.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
variable {K m n : ℕ} {p : ℝ}

namespace Law
variable (P Q : Law K m p)

def damage (y : Row K m) :=
  if P.opt y = Q.opt y then 0 else Real.sqrt (P.tab y (P.opt y) * Q.tab y (Q.opt y))

theorem damage_symm (y : Row K m) : P.damage Q y = Q.damage P y := by
  unfold damage
  by_cases h : P.opt y = Q.opt y
  · simp [h]
  · rw [if_neg h,if_neg (Ne.symm h),mul_comm]

theorem mix_damage :
    risk P.tab (deterministicDecoder (average P.tab Q.tab)) - bayesRisk P.tab ≤
      ∑ y, P.damage Q y := by
  rw [← optimal_zero P.tab,policy_loss,policy_loss,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hp := P.tab_nn y
  have hq := Q.tab_nn y
  rw [average_margin,damage,opt,opt]
  generalize h1 : mapZero P.tab y = a
  generalize h2 : mapZero Q.tab y = b
  cases a <;> cases b <;> simp only [mapZero,decide_eq_false_iff_not,decide_eq_true_eq,
    not_lt] at h1 h2
  · have he : ¬ 0 < P.tab y true - P.tab y false + (Q.tab y true - Q.tab y false) := by linarith
    simp [he]
  · simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
    split
    · rename_i h
      refine le_trans (le_min ?_ ?_) (min_le_root (hp false) (hq true))
      all_goals linarith [hp true,hq false]
    · simp
  · simp only [Bool.true_eq_false,↓reduceIte,decide_eq_true_eq]
    split
    · simp
    · rename_i h
      refine le_trans (le_min ?_ ?_) (min_le_root (hp true) (hq false))
      all_goals linarith [hp false,hq true]
  · have he : 0 < P.tab y true - P.tab y false + (Q.tab y true - Q.tab y false) := by linarith
    simp [he]

theorem full_mass (y : Row K m) (b : Bool) :
    P.tab y b = ∑ x : Pattern K m, if clean x = y ∧ label x = b then iidMass P.prob x else 0 := by
  rcases y with ⟨s,u⟩
  rw [← (unpack K (2*m)).sum_comp,Fintype.sum_prod_type,
    ← (terminalEquiv (2*m)).sum_comp,Fintype.sum_prod_type]
  have he (r : Fin (2*m) → Bool) (d : Bool) (x : Chain K (2*m)) :
      clean (unpack K (2*m) (terminalEquiv (2*m) (r,d),x)) = (r,diff x) ∧
      label (unpack K (2*m) (terminalEquiv (2*m) (r,d),x)) = d := by
    have hu : (fun i => (unpack K (2*m) (terminalEquiv (2*m) (r,d),x) i).2) =
      terminalEquiv (2*m) (r,d) := rfl
    unfold clean label
    rw [hu,Equiv.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  rw [Fintype.sum_eq_single s, Fintype.sum_eq_single b]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [(he s b x).1,(he s b x).2]
    by_cases hx : diff x = u
    · subst u
      simp [history,clean_channel]
      rfl
    · simp [history,noiseless,hx]
  · intro d hd
    exact Finset.sum_eq_zero fun x _ => by rw [(he s d x).2]; simp [hd]
  · intro r hr
    exact Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun x _ => by
      rw [(he r d x).1]; simp [hr]

end Law
end
end RenewalQEC.Distance
