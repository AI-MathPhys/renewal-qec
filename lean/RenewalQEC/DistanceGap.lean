import RenewalQEC.DistanceTilt

/-! # F.4. From finite likelihood comparisons to a positive exponent

Use n = d - 1 edges. The statement is eventual and also applies to any
unbounded subsequence of distances. No existence of a noisy limit is required.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

/-- A pointwise lower bound on the normalized logarithm for all large n. -/
def PositiveGap (M O : ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ Real.log (M n / O n) / ((n:ℝ)+1)

theorem exponential_gap {M O bad : ℕ → ℝ} {A B c C : ℝ}
    (hA : 0 < A) (gap : A < B) (hc : 0 < c)
    (ht : Tendsto bad atTop (𝓝 0))
    (upper : ∀ᶠ n in atTop, 0 < O n ∧ O n ≤ C*A^n)
    (lower : ∀ᶠ n in atTop, c*B^n*(1-bad n) ≤ M n) :
    PositiveGap M O := by
  have hB := hA.trans gap
  obtain ⟨g,hg,hg'⟩ := exists_between ((one_lt_div hA).mpr gap)
  have hg0 : 0 < g := by linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ g*A/B) ((div_lt_one hB).mpr ((lt_div_iff₀ hA).mp hg'))).const_mul C
  rw [mul_zero] at h
  refine ⟨Real.log g/2, half_pos (Real.log_pos hg), ?_⟩
  filter_upwards [upper,lower,ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    h.eventually_lt_const (half_pos hc), eventually_ge_atTop 1] with n ho hm he hp hn
  have hv : g^n ≤ M n / O n := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hB n), mul_pow] at hp
    apply (le_div_iff₀ ho.1).mpr
    calc
      _ ≤ g^n * (C*A^n) := mul_le_mul_of_nonneg_left ho.2 (by positivity)
      _ = C * (g^n * A^n) := by ring
      _ ≤ c/2 * B^n := hp.le
      _ ≤ c * B^n * (1-bad n) := by
        rw [div_mul_eq_mul_div, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := hm
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr
  apply le_trans _ (Real.log_le_log (pow_pos hg0 _) hv)
  rw [Real.log_pow]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.log_pos hg]

/-- The tilted clean-history proof. The finite model must supply its actual
local ratios, the shift classification, the likelihood implication on clean
histories and the oracle upper estimate. The theorem chooses both fractional
powers, the readout interval and the eventual exponent itself. -/
theorem tilted_gap {X : Type*} [Fintype X] {K : ℕ} {ν : X → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hn : ∑ x, ν x = 1)
    {R : X → Mask K → ℝ} (hR : ∀ x i, 0 ≤ R x i)
    (hf : ∀ i, favorable ν (fun x => R x i))
    {F : X → ℝ} (hF : ∀ x, 0 ≤ F x) (hf' : favorable ν F)
    {H a : ℝ} (hH : 0 < H) (gap : H < a)
    (u : ∀ n, PathData K n → Fin (n+1) → Mask K)
    (M O : ℝ → ℕ → ℝ) (loss : ℝ → ∀ n, (Fin (n+1) → X) → ℝ)
    (model : ∀ q : ℝ, 0 ≤ q → q < 1/2 →
      (∃ C : ℝ, ∀ᶠ n in atTop, 0 < O q n ∧ O q n ≤ C*(oracleRate K H q)^n) ∧
      ∀ᶠ n in atTop, (∑ x, loss q n x) ≤ M q n ∧ (∀ x, 0 ≤ loss q n x) ∧
        ∀ x, classRatio R (u n) (q/(1-q)) x < 1 → (∏ i, F (x i)) < 1 →
          a*(cleanRate K a q)^n * iidMass ν x ≤ loss q n x) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 ≤ q → q < q₀ → PositiveGap (M q) (O q) := by
  obtain ⟨t,m,ht,ht',hm,hm',hmom⟩ := common_tilt hν hn hR hf
  obtain ⟨s,r,hs,_,hr,hr',hrmom⟩ := common_tilt (I := Unit) (R := fun x _ => F x)
    hν hn (fun x _ => hF x) (fun _ => hf')
  obtain ⟨q₀,hq₀,hq⟩ := small_readout K hm' ht gap
  refine ⟨q₀,hq₀,fun q h0 h1 => ?_⟩
  obtain ⟨h2,h3,h4⟩ := hq q h0 h1
  obtain ⟨⟨_,ho⟩,hl⟩ := model q h0 h2
  have hb := div_nonneg h0 (show 0 ≤ 1-q by linarith)
  have ho' : 0 < oracleRate K H q := by unfold oracleRate; positivity
  have ha := hH.trans gap
  have hc := ho'.trans h4
  apply exponential_gap ho' h4 ha (moment_decay hm hb hr hr' h3) ho
  filter_upwards [hl] with n hh
  exact (clean_loss hν hn hR ht ht'.le hb hmom (u n) hF hs (hrmom ())
    hh.2.1 (by positivity) hh.2.2).trans hh.1

end
end RenewalQEC.Distance
