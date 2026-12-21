import RenewalQEC.MethodsBase

/-! # F.4. The full sampling-base lower bound on the noisy Markov risk

For each strictly smaller base the bad mass decays exponentially.
The fractional moment for the competing likelihoods and the readout
restriction are fixed independently of the smaller base.
-/
namespace RenewalQEC.Methods
noncomputable section
open Distance Filter Topology
namespace TiltB

variable {K : ℕ} {p h x q a : ℝ}

def Test (K : ℕ) (h p x q : ℝ) :=
  ∃ t m : ℝ, 0 < t ∧ t < 1 ∧ 0 ≤ m ∧
    (∀ i, ∑ z, sample x (p/4/h) z * (markovRatio K h p z i)^t ≤ m) ∧
    m * (1 + (q/(1-q))^t)^K < 1

theorem finite_lower (hk : 0 < K) (hp : 0 < p) (hh : p < h)
    (hx : 1/2 < x) (hx' : x < 1) (h0 : 0 ≤ q) (hq : q < 1/2)
    (test : Test K h p x q) (ha : 0 < a) (hab : a < base h p x) :
    ∀ᶠ n in atTop, a/2*(cleanRate K a q)^n ≤
      deploy (renewal K h p (3/4)) (markov K h p) q n := by
  let B := renewal K h p (3/4)
  let Q := markov K h p
  let ν := sample x (p/4/h)
  let F := changeFactor a h p x
  have hv : q ∈ Set.Icc (0:ℝ) 1 := ⟨h0,by linarith⟩
  have hh0 := hp.trans hh
  have hx0 : 0 < x := by linarith
  have hν := sample_pos hx hx' (by positivity : 0 < p/4/h)
    ((div_lt_iff₀ hh0).mpr (by linarith))
  have hn : ∀ z, 0 ≤ ν z := fun z => (hν z).le
  have hb : ∀ z, 0 ≤ B z := renew_nn hp hh (by norm_num) (by norm_num)
  have hQ : ∀ z, 0 ≤ Q z := markov_nn hp hh
  have hc := competitor_pos hk hp hh
  have hR : ∀ z i, 0 ≤ markovRatio K h p z i := fun z _ => div_nonneg (hQ _) (hc z).le
  have hF : ∀ z, 0 ≤ F z := by
    intro z
    have := sub_pos.mpr hx'
    unfold F changeFactor; split <;> positivity
  have hs' : changeLog a h p x < 0 := by
    rw [log_change ha hp hh0 hx0 hx']
    exact sub_neg.mpr (Real.log_lt_log ha hab)
  obtain ⟨s,r,hs,_,hr,hr',hf⟩ := common_tilt (I := Unit) (R := fun z _ => F z)
    hn (sample_one _ _) (fun z _ => hF z) (fun _ => change_sign ha hp hh0 hx hx' hs' _)
  obtain ⟨t,m,ht,ht',hm,mom,htest⟩ := test
  have hw : 0 ≤ q/(1-q) := div_nonneg h0 (by linarith)
  have ha' : 0 < cleanRate K a q := mul_pos ha (pow_pos (by linarith) _)
  filter_upwards [(moment_decay hm hw hr hr' htest).eventually_lt_const (half_pos one_pos)]
    with n he
  refine le_trans ?_ (restrict_words hb Q hv n _ (boundary_injective hk))
  refine le_trans ?_ (clean_loss hn (sample_one _ _) hR ht ht'.le hw mom
    (increments K n).symm hF hs (hf ()) (fun _ => wordLoss_nn hb Q hv.2 _)
    (mul_nonneg ha.le (pow_nonneg ha'.le n)) ?_)
  · rw [div_mul_eq_mul_div,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro z hg hz
    refine (clean_mass hp hh hq z hz).trans ?_
    have he' := class_forces_error (boundaryWord K) Q hQ (flat K true) hc h0 (by linarith) z hg
    unfold Function.comp at he'
    rw [wordLoss,if_neg he']
    unfold iidMass
    exact le_of_eq (congrArg ((1-q)^(K*n) * ·) (Finset.prod_congr rfl fun i _ =>
      (boundary_B hk hp hh (z i)).symm))

theorem unit_risk {P : Site K → ℝ} (hn : ∀ z, 0 ≤ P z) (hu : ∑ z, P z = 1)
    (Q : Site K → ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    rateRoot (deploy P Q q) n ∈ Set.Icc (0:ℝ) 1 := by
  let δ := deterministicDecoder (chooseML Q q n)
  have h := experiment_nn hn hq n
  have h₀ : 0 ≤ deploy P Q q n :=
    (bayesRisk_nonneg h).trans (bayesRisk_le_risk _ δ)
  have h₁ : deploy P Q q n ≤ 1 := by
    rw [← experiment_one hu q n]
    exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ =>
      mul_le_of_le_one_right (h y b) (sub_le_self _ (δ.nonneg y b))
  exact ⟨Real.rpow_nonneg h₀ _,Real.rpow_le_one h₀ h₁ (by positivity)⟩

theorem liminf_bound (hk : 0 < K) (hp : 0 < p) (hh : p < 1-K*p)
    (hx : 1/2 < x) (hx' : x < 1) (h0 : 0 ≤ q) (hq : q < 1/2)
    (test : Test K (1-K*p) p x q) :
    (1-q)^K * base (1-K*p) p x ≤
      liminf (rateRoot (deploy (source K p (3/4)) (markov K (1-K*p) p) q)) atTop := by
  let h := (1:ℝ)-K*p
  let M := deploy (source K p (3/4)) (markov K h p) q
  have hu : ∀ n, rateRoot M n ∈ Set.Icc (0:ℝ) 1 :=
    unit_risk (renew_nn hp hh (by norm_num) (by norm_num)) (source_one hk p (3/4))
      _ ⟨h0,by linarith⟩
  have hi : atTop.IsBoundedUnder (· ≤ ·) (rateRoot M) := isBoundedUnder_of ⟨1,fun n => (hu n).2⟩
  have hl : atTop.IsBoundedUnder (· ≥ ·) (rateRoot M) := isBoundedUnder_of ⟨0,fun n => (hu n).1⟩
  apply (le_liminf_iff hi.isCoboundedUnder_ge hl).mpr
  intro b hb
  have hw : 0 < (1-q)^K := pow_pos (by linarith) _
  have hv : 0 < base h p x := base_pos hp (hp.trans hh) (by linarith) hx'
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hv ((div_lt_iff₀ hw).mpr
    (by rw [mul_comm]; exact hb : b < base h p x * (1-q)^K)))
  obtain ⟨ha₀,ha₁⟩ := max_lt_iff.mp ha
  exact lower_root (half_pos ha₀) (mul_pos ha₀ hw) ((div_lt_iff₀ hw).mp ha₁)
    (finite_lower hk hp hh hx hx' h0 hq test ha₀ ha')

end TiltB
end
end RenewalQEC.Methods
