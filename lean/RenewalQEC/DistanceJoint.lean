import RenewalQEC.DistanceVanishing

/-! # F.3. Joint small-rate, large-distance equivalent for the exact risk ratio

Here d = 2m+1. The ratio of the two sides tends to one even if d p diverges.
There is no monotonicity or lower bound on the positive sequence of rates.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


def jointScale (K m : ℕ) (p : ℝ) :=
  2/((K:ℝ)-1) * ((1-K*p)/(1-K*p-p/4))^m

theorem joint_equivalent (hk : 2 ≤ K) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] 0)) :
    Tendsto (fun m => (riskRatio K m (p m)-1) / jointScale K m (p m)) atTop (𝓝 1) := by
  have hk' : 1 < (K:ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hc := sub_pos.mpr hk'
  have h := ((excess_joint hk hp).div (oracle_joint hk hp) hc.ne').div_const (2/((K:ℝ)-1))
  rw [div_self (by positivity : (2:ℝ)/((K:ℝ)-1) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [hp.eventually (near_low hk),
    (oracle_joint hk hp).eventually (lt_mem_nhds hc)] with m g ho
  have ha := g.positive.1
  have hh := g.positive.2
  have h0 := g.hp
  have hn := rows_pos m
  have hu : 0 < trueOracle K m (p m) :=
    (div_pos_iff_of_pos_right (top_pos m h0 ha)).mp ho
  simp only [Pi.div_apply,riskRatio,jointScale,topTerm,div_pow]
  field_simp

theorem joint_crossover (hk : 2 ≤ K) {p : ℕ → ℝ} {τ : ℝ}
    (hp : Tendsto p atTop (𝓝[>] 0))
    (ht : Tendsto (fun m : ℕ => ((2*m+1:ℕ):ℝ)*p m) atTop (𝓝 τ)) :
    Tendsto (fun m => riskRatio K m (p m)) atTop (𝓝 (1+2/((K:ℝ)-1)*Real.exp (τ/8))) := by
  have hc : 0 < (K:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < K by omega))
  have hs := (crossover_base K hp ht).const_mul (2/((K:ℝ)-1))
  have h := ((joint_equivalent hk hp).mul hs).const_add 1
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hp.eventually (near_low hk)] with m g
  have ha := g.positive.1
  have hh := g.positive.2
  change 1 + (riskRatio K m (p m)-1)/jointScale K m (p m)*jointScale K m (p m) = _
  rw [div_mul_cancel₀ _ (by unfold jointScale; positivity)]
  ring

end
end RenewalQEC.Distance
