import RenewalQEC.DistanceNumericalShifts

/-! # Supplement F.4. Positive noisy exponent on the stated closed interval

The exponent itself need not have a limit. The lower bound is on the
eventual log risk ratio divided by distance. The upper endpoint is included.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Numerical

def B := renewal 2 0.94 0.03 (3/4)
def Q := markov 2 0.94 0.03

theorem H_pos : 0 < H := by unfold H; norm_num

theorem affinity_bound : (∀ u, oddAffinity B B u ≤ H) ∧ ∃ u, oddAffinity B B u = H := by
  have hm := affinity_max (b := 0.03*(1-3/4)) (by decide : 2 ≤ 2)
    (show 0 ≤ (0.94:ℝ)-0.03*(1-3/4) by norm_num)
    (show 0 ≤ (0.03:ℝ)*(3/4) by norm_num) (by norm_num : (0:ℝ) ≤ 0.03) (by norm_num)
  have he : idealBase (0.94-0.03*(1-3/4)) (0.03*(1-3/4)) (0.03*(3/4)) 0.03 = H := by
    rw [show (0.03:ℝ)*(1-3/4) = 0.03/4 by norm_num,
      show (0.03:ℝ)*(3/4) = 3*0.03/4 by norm_num, lawB_base (by norm_num) (by norm_num)]
    rfl
  rw [he] at hm
  exact hm

theorem S12_explicit {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ (1/10:ℝ)^23000) :
    PositiveGap (deploy B Q q) (oracle B q) := by
  have h1 : q < 1/2 := lt_of_le_of_lt (hq.trans cutoff_le) (by norm_num)
  have hv : q ∈ Set.Icc (0:ℝ) 1 := ⟨h0,by linarith⟩
  have hp : (0:ℝ) < 0.03 := by norm_num
  have hh : (0.03:ℝ) < 0.94 := by norm_num
  have hk : 0 < 2 := by decide
  have ha : 0 < a := by norm_num [a]
  have hb : ∀ z, 0 ≤ B z := renew_nn hp hh (by norm_num) (by norm_num)
  have hQ : ∀ z, 0 ≤ Q z := markov_nn hp hh
  have hc := competitor_pos hk hp hh
  have hR : ∀ z i, 0 ≤ R z i := fun z _ => div_nonneg (hQ _) (hc z).le
  have hn : ∀ z, 0 ≤ ν z := fun z => (ν_pos z).le
  let F := changeFactor a 0.94 0.03 x
  have hF : ∀ z, 0 ≤ F z := by
    intro z
    unfold F changeFactor
    split <;> norm_num [a,x]
  obtain ⟨s,r,hs,_,hr,hr',hf⟩ := common_tilt (I := Unit) (R := fun z _ => F z)
    hn ν_one (fun z _ => hF z) (fun _ => change_sign ha hp (hp.trans hh) (by norm_num [x])
      (by norm_num [x]) change_negative _)
  have hw : 0 ≤ q/(1-q) := div_nonneg h0 (by linarith)
  have ho : 0 < oracleRate 2 H q := by
    have := H_pos
    unfold oracleRate
    positivity
  obtain ⟨hu,u,hu'⟩ := affinity_bound
  have he : 0 < oddAffinity B B u := hu'.symm ▸ H_pos
  refine exponential_gap ho (exponent_test h0 hq) ha
    (moment_decay (by norm_num [m]) hw hr hr' (moment_test h0 hq))
    (Eventually.of_forall fun n => ⟨oracle_positive hb he hv n,
      chain_oracle_upper hb hv H_pos.le hu n⟩) ?_
  apply Eventually.of_forall
  intro n
  have hc' : 0 < cleanRate 2 a q := ho.trans (exponent_test h0 hq)
  refine le_trans ?_ (restrict_words hb Q hv n _ (boundary_injective hk))
  refine clean_loss hn ν_one hR t_bounds.2.1 t_bounds.2.2.le hw moment
    (increments 2 n).symm hF hs (hf ()) (fun _ => wordLoss_nn hb Q hv.2 _) (by positivity) ?_
  intro z hg hz
  refine (clean_mass hp hh h1 z hz).trans ?_
  have hf' := class_forces_error (boundaryWord 2) Q hQ (flat 2 true) hc h0 (by linarith) z hg
  unfold Function.comp at hf'
  rw [wordLoss,if_neg hf']
  unfold iidMass
  exact le_of_eq (congrArg ((1-q)^(2*n) * ·) (Finset.prod_congr rfl fun i _ =>
    (boundary_B hk hp hh (z i)).symm))

end Numerical
end
end RenewalQEC.Distance
