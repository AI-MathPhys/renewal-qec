import RenewalQEC.DistanceChainFloor

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed

/-! # F.4. Matrix powers and spectral upper bounds -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

open scoped Matrix.Norms.Operator
open Matrix

def complexMatrix (L : Mask K → Mask K → ℝ) : Matrix (Mask K) (Mask K) ℂ :=
  Matrix.of fun i j => (L i j : ℂ)

def radius (L : Mask K → Mask K → ℝ) :=
  (spectralRadius ℂ (complexMatrix L)).toReal

theorem walk_vector (L : Mask K → Mask K → ℝ) (n : ℕ) (i : Mask K) :
    (walk L n i : ℂ) = ((complexMatrix L)^n *ᵥ (fun _ => (1:ℂ))) i := by
  induction n generalizing i with
  | zero => simp [walk]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, walk, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, ih, Matrix.mulVec, dotProduct, complexMatrix, Matrix.of_apply]

theorem walk_norm (L : Mask K → Mask K → ℝ) (n : ℕ) (i : Mask K) :
    walk L n i ≤ ‖complexMatrix L ^ n‖ := by
  let v : Mask K → ℂ := fun _ => 1
  have h := Matrix.linfty_opNorm_mulVec (complexMatrix L ^ n) v
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp [v])
  have ht := (norm_le_pi_norm ((complexMatrix L ^ n) *ᵥ v) i).trans h
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs, ← Complex.norm_real, walk_vector]
  exact ht.trans (mul_le_of_le_one_right (norm_nonneg _) hv)

theorem gelfand_bound (L : Mask K → Mask K → ℝ) {a : ℝ} (ha : radius L < a) :
    ∀ᶠ n in atTop, ‖complexMatrix L ^ n‖ ≤ a^n := by
  have htop : spectralRadius ℂ (complexMatrix L) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm (complexMatrix L))
  have h := (ENNReal.tendsto_toReal htop).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (complexMatrix L))
  filter_upwards [h.eventually_lt_const ha,eventually_gt_atTop 0] with n hl hn
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
    one_div] at hl
  have ht := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hl.le n
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne'] at ht

def transfer (P Q : Site K → ℝ) (q : ℝ) (u v : Mask K) :=
  edge (alpha q) u v * oddAffinity P Q v

theorem cross_eventual {P Q : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {a : ℝ} (ha : radius (transfer P Q q) < a) :
    ∀ᶠ n in atTop, cross (experiment P q n) (experiment Q q n) ≤
      (∑ i, oddAffinity P Q i)*a^n := by
  filter_upwards [gelfand_bound _ ha] with n hn
  apply (chain_transfer hp hQ hq n).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((walk_norm (transfer P Q q) n i).trans hn) (odd_nn P Q i)

def rateRoot (D : ℕ → ℝ) (n : ℕ) := (D n)^(((n+1:ℕ):ℝ)⁻¹)

theorem eventual_root {D : ℕ → ℝ} (hd : ∀ n, 0 ≤ D n) {C a b : ℝ}
    (ha : 0 ≤ a) (hb : a < b) (h : ∀ᶠ n in atTop, D n ≤ C*a^n) :
    ∀ᶠ n in atTop, rateRoot D n ≤ b := by
  have hb0 := ha.trans_lt hb
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg ha hb0.le) ((div_lt_one hb0).mpr hb)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hb0,h] with n hu h1
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hb0 n), ← pow_succ'] at hu
  have he := Real.rpow_le_rpow (hd n) (h1.trans hu.le) (by positivity : 0 ≤ ((n+1:ℕ):ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast hb0.le (Nat.succ_ne_zero n)] at he

theorem upper_rate {D : ℕ → ℝ} (hd : ∀ n, 0 ≤ D n) {r : ℝ}
    (h : ∀ b > r, ∀ᶠ n in atTop, rateRoot D n ≤ b) : limsup (rateRoot D) atTop ≤ r := by
  have hc : atTop.IsBoundedUnder (· ≥ ·) (rateRoot D) :=
    isBoundedUnder_of ⟨0,fun n => Real.rpow_nonneg (hd n) _⟩
  apply forall_gt_iff_le.mp
  intro b hb
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  exact lt_of_le_of_lt (limsup_le_of_le hc.isCoboundedUnder_le (h a ha)) ha'

theorem oracle_spectral {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    limsup (rateRoot (oracle P q)) atTop ≤ radius (transfer P P q) := by
  have hd (n) : 0 ≤ oracle P q n := bayesRisk_nonneg (experiment_nn hp hq n)
  apply upper_rate hd
  intro b hb
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  apply eventual_root (C := ∑ i, oddAffinity P P i) hd
    (ENNReal.toReal_nonneg.trans ha.le) ha'
  filter_upwards [cross_eventual hp hp hq ha] with n hn
  exact (cross_oracle _ (experiment_nn hp hq n)).trans hn

def commonRisk (P Q : Site K → ℝ) (q : ℝ) (n : ℕ) :=
  minimax (experiment P q n) (experiment Q q n)

theorem common_nn {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (Q : Site K → ℝ)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : 0 ≤ commonRisk P Q q n :=
  (minimax_le _ (experiment Q q n) (deterministicDecoder fun _ => false)
    (bayesRisk_nonneg (experiment_nn hp hq n))).1

/-- Simultaneously move the numerator and both floors into the strict
interior. The denominator remains nonzero throughout. -/
theorem slack {A B r b : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h : r / Real.sqrt (A*B) < b) :
    ∃ x y z : ℝ, 0 < x ∧ x < A ∧ 0 < y ∧ y < B ∧ r < z ∧ z / Real.sqrt (x*y) < b := by
  obtain ⟨z,hz,hz'⟩ := exists_between ((div_lt_iff₀ (by positivity)).mp h)
  have h1 : Tendsto (fun t : ℝ => t*A) (𝓝 1) (𝓝 A) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 1)).mul_const A
  have h2 : Tendsto (fun t : ℝ => t*B) (𝓝 1) (𝓝 B) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 1)).mul_const B
  have h3 := (tendsto_nhdsWithin_of_tendsto_nhds
    (((h1.mul h2).sqrt).const_mul b) (s := Set.Iio 1)).eventually_const_lt hz'
  have h4 : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have h5 : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t,ht,ht0,ht1⟩ := (h3.and (h4.and h5)).exists
  exact ⟨t*A,t*B,z,by positivity,mul_lt_of_lt_one_left ha ht1,by positivity,
    mul_lt_of_lt_one_left hb ht1,hz,(div_lt_iff₀ (by positivity)).mpr ht⟩

theorem common_eventual {P Q : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {u v : Mask K}
    (hu : 0 < oddAffinity P P u) (hv : 0 < oddAffinity Q Q v)
    {b : ℝ} (hb : radius (transfer P Q q) / Real.sqrt (oddAffinity P P u * oddAffinity Q Q v) < b) :
    ∀ᶠ n in atTop, rateRoot (commonRisk P Q q) n ≤ b := by
  have hr : 0 ≤ radius (transfer P Q q) := ENNReal.toReal_nonneg
  obtain ⟨x,y,z,hx,hx',hy,hy',hz,ht⟩ := slack hu hv hb
  apply eventual_root (C := ∑ i, oddAffinity P Q i) (common_nn hp Q hq)
    (div_nonneg (hr.trans hz.le) (Real.sqrt_nonneg _)) ht
  filter_upwards [oracle_eventual hp hq hx hx',oracle_eventual hQ hq hy hy',
    cross_eventual hp hQ hq hz] with n h1 h2 h3
  have h4 := (pow_pos hx n).trans_le h1
  have h5 := (pow_pos hy n).trans_le h2
  apply (cross_minimax _ _ (experiment_nn hp hq n) (experiment_nn hQ hq n) h4 h5).trans
  rw [div_pow, ← mul_div_assoc]
  refine div_le_div₀ (mul_nonneg (Finset.sum_nonneg fun i _ => odd_nn _ _ _)
    (pow_nonneg (hr.trans hz.le) _)) h3 (by positivity) ?_
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt (by positivity), mul_pow]
  exact mul_le_mul h1 h2 (by positivity) h4.le

theorem common_spectral {P Q : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {u v : Mask K}
    (hu : 0 < oddAffinity P P u) (hv : 0 < oddAffinity Q Q v) :
    limsup (rateRoot (commonRisk P Q q)) atTop ≤
      radius (transfer P Q q) / Real.sqrt (oddAffinity P P u * oddAffinity Q Q v) :=
  upper_rate (common_nn hp Q hq) fun _ hb => common_eventual hp hQ hq hu hv hb

theorem spectral_decay {P Q : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {u v : Mask K}
    (hu : 0 < oddAffinity P P u) (hv : 0 < oddAffinity Q Q v)
    (gap : radius (transfer P Q q) < Real.sqrt (oddAffinity P P u * oddAffinity Q Q v)) :
    Tendsto (commonRisk P Q q) atTop (𝓝 0) := by
  have hr : 0 ≤ radius (transfer P Q q) := ENNReal.toReal_nonneg
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_one (by positivity)).mpr gap)
  have hb0 := (div_nonneg hr (Real.sqrt_nonneg _)).trans hb.le
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb').comp (tendsto_add_atTop_nat 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (common_nn hp Q hq))
  filter_upwards [common_eventual hp hQ hq hu hv hb] with n hn
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (common_nn hp Q hq n) _) hn (n+1)
  unfold rateRoot at h
  rw [Real.rpow_inv_natCast_pow (common_nn hp Q hq n) (Nat.succ_ne_zero n)] at h
  exact h

end
end RenewalQEC.Distance
