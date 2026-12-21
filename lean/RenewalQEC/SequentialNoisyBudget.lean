import RenewalQEC.SequentialBoxSigns

/-! # B.3. Finite noisy sample size sufficient for certification

At either witness law, two Hoeffding radii suffice to cover the entire
random feasible set around the population moments. On that event the
feasible set contains the true law and both extrema have the correct sign.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NoisyBox

set_option maxHeartbeats 600000 in
theorem radius {N : ℕ} (hn : 66228968 ≤ N) :
    hoeffdingRadius 5 N (1/20) ≤ 1/2500 := by
  have h : (200:ℝ) ≤ Real.exp 5.29831744 := by
    have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.66228968) 12
    rw [show (5.29831744:ℝ) = (↑(8:ℕ):ℝ)*0.66228968 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial])
      (pow_le_pow_left₀ (by positivity) e 8)
  have hlog := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 200)).mpr h
  have he : (66228968:ℝ) ≤ N := by exact_mod_cast hn
  unfold hoeffdingRadius
  apply (Real.sqrt_le_iff).mpr
  rw [div_le_iff₀ (by linarith : (0:ℝ) < N)]
  norm_num
  linarith

def law (b : Bool) := if b then witnessLawB else witnessLawA
def truth (b : Bool) := mkCertParam 3 (law b).rate (returnProb (law b).pmf) (1/20) (1/10)

theorem params (b : Bool) : (law b).rate = 1/3 ∧ returnProb (law b).pmf 1 = 0 ∧
    returnProb (law b).pmf 2 = (if b then 8/9 else 2/3) := by
  cases b
  · exact witnessLawA_params
  · exact witnessLawB_params

theorem true_moments (b : Bool) : forwardMoments 3 (truth b) = center b := by
  have h := params b
  funext j
  fin_cases j <;>
    norm_num [center, forwardMoments,truth,mkCertParam,CertParam.p,CertParam.qL,
      CertParam.qR,CertParam.ret,CertParam.rVec,h.1,h.2.1,h.2.2]
  cases b <;> norm_num

set_option maxHeartbeats 500000 in
theorem certify {b : Bool} {ε : ℝ} (he : ε ≤ 1/2500) {v : Fin 5 → ℝ}
    (hv : ∀ i, |v i - forwardMoments 3 (truth b) i| ≤ ε) :
    let C := feasibleSet 3 v ε
    truth b ∈ C ∧ (if b then 0 < certLower margin C else certUpper margin C < 0) := by
  let C := feasibleSet 3 v ε
  have hr : (law b).rate ≤ 1/2 := by rw [(params b).1]; norm_num
  have hs := mkCertParam_of_waitingTimeLaw_valid (T := 3) (law b) hr
    (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
  have hm : truth b ∈ C := ⟨⟨hs.1,fun i => by rw [abs_sub_comm]; exact hv i⟩,hs.2⟩
  have cover (θ : CertParam 3) (hθ : θ ∈ C) : Box θ b := by
    apply enclose hθ.1.1
    intro i
    rw [← true_moments]
    exact (abs_sub_le _ (v i) _).trans
      ((add_le_add (hθ.1.2 i) (hv i)).trans (by linarith))
  have hc : Continuous margin := continuous_rep3NoisyMargin _
  obtain ⟨⟨l,hl,el,_⟩,⟨u,hu,eu,_⟩⟩ :=
    certBounds_attained (isCompact_feasibleSet 3 v ε) ⟨_,hm⟩ hc
  refine ⟨hm,?_⟩
  dsimp only
  rw [← el,← eu]
  have h₁ := signs (cover l hl)
  have h₂ := signs (cover u hu)
  split
  · rename_i e
    rw [if_pos e] at h₁
    exact h₁
  · rename_i e
    rw [if_neg e] at h₂
    exact h₂

theorem noisy_budget {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hn : 66228968 ≤ N) (b : Bool) {X : Fin 5 → Fin N → Ω → ℝ}
    (ind : ∀ j, iIndepFun (X j) μ) (meas : ∀ j i, Measurable (X j i))
    (bd : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (-1 : ℝ) 1)
    (mean : ∀ j i, μ[X j i] = forwardMoments 3 (truth b) j) :
    let C := fun ω => feasibleSet 3 (fun j => (∑ i, X j i ω) / (N : ℝ))
      (hoeffdingRadius 5 N (1/20))
    19/20 ≤ μ.real {ω | truth b ∈ C ω ∧
      (if b then 0 < certLower margin (C ω) else certUpper margin (C ω) < 0)} := by
  have h := hoeffding_simultaneous_moments (by decide : 0 < 5) (by omega : 0 < N)
    ind meas bd mean (by norm_num : (0:ℝ) < 1/20) (by norm_num)
  rw [show (19:ℝ)/20 = 1-1/20 by norm_num]
  exact h.trans (measureReal_mono fun ω hω => certify (radius hn) hω)

end NoisyBox

end
end RenewalQEC.Sequential
