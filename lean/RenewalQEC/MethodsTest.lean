import RenewalQEC.MethodsChange
import RenewalQEC.DistanceNumericalGap

/-! # F.4. Validity of the sampling lower bound at small readout rates -/
namespace RenewalQEC.Methods
noncomputable section
open Distance Filter Topology
namespace TiltB

variable {K : ℕ} {p h x q a : ℝ}

theorem small_noise (hk : 0 < K) (hp : 0 < p) (hh : p < 1-K*p)
    (hx : 1/2 < x) (hx' : x < 1) (hy : lastMean x (p/4/(1-K*p)) < 1/2) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 ≤ q → q < q₀ →
      (1-q)^K * base (1-K*p) p x ≤ liminf
        (rateRoot (deploy (source K p (3/4)) (markov K (1-K*p) p) q)) atTop := by
  let h := (1:ℝ)-K*p
  have hh0 : 0 < h := hp.trans hh
  have hv := sample_pos hx hx' (by positivity : 0 < p/4/h)
    ((div_lt_iff₀ hh0).mpr (by unfold h at *; linarith))
  have hr (i : Mask K) : favorable (sample x (p/4/h)) (fun z => markovRatio K h p z i) := by
    rcases classify_even hk hp hh i with he | he | ⟨z,hz⟩
    · rw [he]; exact (endpoint_signs hp hh hx hy).1
    · rw [he]; exact (endpoint_signs hp hh hx hy).2
    · exact Or.inl ⟨z,hv z,hz⟩
  have hn : ∀ z i, 0 ≤ markovRatio K h p z i :=
    fun z _ => div_nonneg (markov_nn hp hh _) (competitor_pos hk hp hh z).le
  obtain ⟨t,m,ht,ht',hm,hm',hmom⟩ :=
    common_tilt (fun z => (hv z).le) (sample_one _ _) hn hr
  obtain ⟨q₀,hq₀,hq⟩ := small_readout K hm' ht zero_lt_one
  refine ⟨q₀,hq₀,fun q h0 h1 => ?_⟩
  exact liminf_bound hk hp hh hx hx' h0 (hq q h0 h1).1
    ⟨t,m,ht,ht',hm,hmom,(hq q h0 h1).2.1⟩

open Distance.Numerical in
theorem numerical_bound (h0 : 0 ≤ q) (hq : q ≤ (1/10:ℝ)^23000) :
    (1-q)^2 * 0.33527 < liminf (rateRoot (deploy B Q q)) atTop := by
  have h1 : q < 1/2 := (hq.trans cutoff_le).trans_lt (by norm_num)
  have hs : Test 2 0.94 0.03 Numerical.x q :=
    ⟨t,m,t_bounds.2.1,t_bounds.2.2,by norm_num [m],moment,moment_test h0 hq⟩
  have he : (1:ℝ)-(2:ℕ)*0.03 = 0.94 := by norm_num
  have hb := liminf_bound (by decide : 0 < 2) (by norm_num : (0:ℝ) < 0.03)
    (by norm_num) (by norm_num [Numerical.x] : (1:ℝ)/2 < Numerical.x)
    (by norm_num [Numerical.x]) h0 h1 (by rw [he]; exact hs)
  unfold source at hb
  rw [he] at hb
  exact (mul_lt_mul_of_pos_left sampling_base (pow_pos (by linarith : 0 < 1-q) 2)).trans_le hb

end TiltB
end
end RenewalQEC.Methods
