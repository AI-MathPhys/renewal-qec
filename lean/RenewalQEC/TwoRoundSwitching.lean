import RenewalQEC.MathlibExt.RenewalProcess
import RenewalQEC.MathlibExt.BayesDecision
import RenewalQEC.ThreeRoundWitness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Round Switching Boundaries & Persistent-Recurrence Reversal

Formalizes:
* Constructive stationary renewal waiting-time laws (`twoRoundWaitingLaw`, `iidGeomLaw`,
  `tableS1RefractoryLaw`, `tableS1PersistentLaw`) realizing arbitrary two-round parameters
  `(p, r₁)` and exact Supplementary Table S1 laws.
* **Theorem S1 (`thm:switch`, SI Section A.2)**:
  - Exact two-round logical-coset masses `W_I = a^(d-w) c^w + a^w c^(d-w)` and `W_X = 2 b^d`
    on the repeated syndrome record `(H e_S, H e_S)` for odd-distance repetition codes
    `d = 2m + 1 ≥ 3` and support weight `1 ≤ w ≤ m`.
  - Memoryless i.i.d. strict dominance of `I` (SI Eq. (S8)):
    `W_I - W_X = b^(2w) [(1-p)^(d-2w) - p^(d-2w)]² > 0`.
  - Existence and uniqueness of the critical recurrence `u_*(p; d, w) ∈ (0, p)` separating
    `X_L` (`u < u_*`) from `I` (`u > u_*`), tied to constructive `WaitingTimeLaw` realizations.
  - Fixed-distance small-`p` asymptotic law `u_*(p; d, w) = 2^(1/w) p^((d-w)/w) [1 + O(p)]`,
    with explicit `w = 1` (`u_*/p ~ 2 p^(d-2)`) and half-distance `w = m` (`u_*/p ~ (2p)^(1/m)`)
    corollaries.
  - Large-distance fixed-`p` limit at half-distance `w = m`: exact equation `(ac/b²)^m = 2b/(a+c)`
    and convergence `u_*(p; 2m + 1, m) → p` from below (`𝓝[<] p`) as `m → ∞`.
* **SI Section A.3 (`supp:note5`) — Persistent recurrence reversal & 3-round extension**:
  - Split two-round syndrome `(H e_{S₁}, H e_{S₂})` exact trajectory sums over all compatible
    two-round histories `W_rep = b^(m+1)(a^m + c^m)` and `W_comp = b^m (a c^m + a^m c)`, i.i.d.
    strict dominance `W_rep > W_comp` (SI Eq. (S11)), existence and uniqueness of `u_burst(p; 2m+1)
    ∈ (p, 1)`, and exact threshold limits `u_burst(p; 3) → 1/3` and `u_burst(p; d) → 1/2` (`d ≥ 5`).
  - Three-round separated syndrome `(H e_{S₁}, 0, H e_{S₂})` under `r₁ = 0, r₂ = v`: full
    three-round trajectory summation showing all `c₂ = true` histories vanish identically by dead
    time and the `c₂ = false` histories yield the exact split weights with `(a', b', c')`, with
    unique burst threshold `v_burst(p; 2m+1) ∈ (0, 1)` converging to `1/3` (`d = 3`) and `1/2`
    (`d ≥ 5`), instantiated on `deadTimeWaitingLaw`.
* **Supplementary Table S1 (`tab:two_round_classes`)**: full microscopic 16-record evaluation of
  `rep3JointMass (T := 2)` on the concrete waiting-time laws (`iidGeomLaw`, `tableS1RefractoryLaw`,
  `tableS1PersistentLaw`), proving exact symmetry-class multiplicities `(1, 6, 3, 6)`, Bayes
  optimality of the explicit i.i.d. MAP decoder under `iidGeomLaw (1/3)`, unconditional risks
  `5/12` vs `3/8` (gain `1/24`) under `tableS1RefractoryLaw`, and split-record reversal
  `90:54` → `14:66` (`/ 4096`) under `tableS1PersistentLaw`.
-/

namespace RenewalQEC

open scoped BigOperators Topology
open Filter

/-! ### 1. Constructive waiting-time laws for two-round switching and Table S1 -/

private lemma tendsto_nat_mul_pow_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [zero_pow (by omega : n ≠ 0)]
  · let δ : ℝ := (1 - q) / q
    have hδpos : 0 < δ := div_pos (sub_pos.mpr hq1) hqpos
    have h1d : 1 + δ = 1 / q := by dsimp only [δ]; field_simp [ne_of_gt hqpos]; ring
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hnn : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
        push_cast
        nlinarith
    have hquad : ∀ n : ℕ, ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ (1 + δ) k]
        have hb := hbern k
        have h1 : (1 + (k : ℝ) * δ) * δ ≤ (1 + δ) ^ k * δ :=
          mul_le_mul_of_nonneg_right hb (le_of_lt hδpos)
        push_cast
        nlinarith [ih, h1, hδpos]
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (4 / δ ^ 2))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hqpow : q ^ n = 1 / (1 + δ) ^ n := by
      rw [h1d, one_div_pow, one_div_one_div]
    have hlow : ((n : ℝ) ^ 2 / 4) * δ ^ 2 ≤ (1 + δ) ^ n := by
      have h1 : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)) (hquad n)
    have hlow_pos : 0 < ((n : ℝ) ^ 2 / 4) * δ ^ 2 := by positivity
    rw [hqpow]
    calc (n : ℝ) * (1 / (1 + δ) ^ n)
        ≤ (n : ℝ) * (1 / (((n : ℝ) ^ 2 / 4) * δ ^ 2)) := by
          gcongr
      _ = (4 / δ ^ 2) / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hδpos]

private lemma hasSum_succ_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * q ^ k) (1 / (1 - q) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have h1mq : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (sub_pos.mpr hq1))
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * q ^ k =
        (1 - ((n + 1 : ℕ) : ℝ) * q ^ n + (n : ℝ) * q ^ (n + 1)) / (1 - q) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, div_add' _ _ _ h1mq]
      congr 1
      push_cast
      rw [pow_succ q m, pow_succ q (m + 1)]
      ring
  simp_rw [hpart]
  have hnq : Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) :=
    tendsto_nat_mul_pow_zero hq0 hq1
  have hq : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) =
        fun n : ℕ => (n : ℝ) * q ^ n + q ^ n := by
      funext n; push_cast; ring
    rw [heq]
    simpa using hnq.add hq
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * q ^ (n + 1)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => (n : ℝ) * q ^ (n + 1)) =
        fun n : ℕ => ((n : ℝ) * q ^ n) * q := by
      funext n; rw [pow_succ]; ring
    rw [heq]
    simpa using hnq.mul_const q
  have hnum : Tendsto (fun n : ℕ => 1 - ((n + 1 : ℕ) : ℝ) * q ^ n + (n : ℝ) * q ^ (n + 1))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub h1).add h2
  exact hnum.div_const ((1 - q) ^ 2)

/-- Memoryless i.i.d. geometric waiting-time law `f_w = p (1 - p)^(w - 1)` for `w ≥ 1` (`f_0 = 0`),
with stationary fault rate `p` and constant return probability `r_k = p` for all `k ≥ 1`. -/
noncomputable def iidGeomLaw {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : WaitingTimeLaw where
  pmf w := if w = 0 then 0 else p * (1 - p) ^ (w - 1)
  pmf_zero := rfl
  pmf_nonneg w := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_of_lt hp0) (pow_nonneg (sub_nonneg.mpr (le_of_lt hp1)) _)
  pmf_summable := by
    have hshift : Summable (fun k : ℕ => p * (1 - p) ^ k) :=
      ((hasSum_geometric_of_lt_one (sub_nonneg.mpr (le_of_lt hp1)) (by linarith)).mul_left p).summable
    refine (summable_nat_add_iff 1).mp ?_
    simpa using hshift
  tsum_pmf := by
    have hshift : HasSum (fun k : ℕ => p * (1 - p) ^ k) 1 := by
      have hg := (hasSum_geometric_of_lt_one (sub_nonneg.mpr (le_of_lt hp1)) (by linarith)).mul_left p
      have hval : p * (1 - (1 - p))⁻¹ = 1 := by field_simp [ne_of_gt hp0]; ring
      rwa [hval] at hg
    have hs : Summable (fun w : ℕ => if w = 0 then (0 : ℝ) else p * (1 - p) ^ (w - 1)) := by
      refine (summable_nat_add_iff 1).mp ?_
      simpa using hshift.summable
    rw [hs.tsum_eq_zero_add]
    simpa using hshift.tsum_eq
  mean_summable := by
    have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (p * (1 - p) ^ k)) := by
      have hs := ((hasSum_succ_mul_geometric (sub_nonneg.mpr (le_of_lt hp1)) (by linarith)).mul_left p).summable
      have heq : (fun k : ℕ => p * (((k + 1 : ℕ) : ℝ) * (1 - p) ^ k)) =
          fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (p * (1 - p) ^ k) := by funext k; ring
      rwa [heq] at hs
    refine (summable_nat_add_iff 1).mp ?_
    simpa using hshift

lemma iidGeomLaw_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (iidGeomLaw hp0 hp1).mean = 1 / p := by
  unfold WaitingTimeLaw.mean
  rw [(iidGeomLaw hp0 hp1).mean_summable.tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) * (iidGeomLaw hp0 hp1).pmf 0 = 0 := by simp
  rw [h0, zero_add]
  have hshift : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (iidGeomLaw hp0 hp1).pmf (k + 1)) (1 / p) := by
    have hs := (hasSum_succ_mul_geometric (sub_nonneg.mpr (le_of_lt hp1)) (by linarith)).mul_left p
    have hval : p * (1 / (1 - (1 - p)) ^ 2) = 1 / p := by field_simp [ne_of_gt hp0]; ring
    rw [hval] at hs
    have heq : (fun k : ℕ => p * (((k + 1 : ℕ) : ℝ) * (1 - p) ^ k)) =
        fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (iidGeomLaw hp0 hp1).pmf (k + 1) := by
      funext k
      simp [iidGeomLaw]
      ring
    rwa [heq] at hs
  exact hshift.tsum_eq

lemma iidGeomLaw_rate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (iidGeomLaw hp0 hp1).rate = p := by
  rw [WaitingTimeLaw.rate, iidGeomLaw_mean hp0 hp1, one_div_one_div]

lemma iidGeomLaw_returnProb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ k : ℕ, 1 ≤ k → returnProb (iidGeomLaw hp0 hp1).pmf k = p := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => omega
    | succ m =>
      rw [returnProb, Finset.sum_range_succ, Nat.sub_self, returnProb_zero, mul_one]
      have hpre : ∑ j ∈ Finset.range m,
          (iidGeomLaw hp0 hp1).pmf (j + 1) * returnProb (iidGeomLaw hp0 hp1).pmf (m - j) =
          p * (1 - (1 - p) ^ m) := by
        have hstep : ∀ j ∈ Finset.range m,
            (iidGeomLaw hp0 hp1).pmf (j + 1) * returnProb (iidGeomLaw hp0 hp1).pmf (m - j) =
              p * (p * (1 - p) ^ j) := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          rw [ih (m - j) (by omega) (by omega)]
          simp only [iidGeomLaw, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          ring
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← Finset.mul_sum]
        have hgeom : ∑ j ∈ Finset.range m, (1 - p) ^ j = (1 - (1 - p) ^ m) / p := by
          have h := geom_sum_mul (1 - p) m
          have hpne : p ≠ 0 := ne_of_gt hp0
          have h1 : (1 - p) - 1 = -p := by ring
          rw [h1] at h
          field_simp [hpne]
          linarith
        rw [hgeom]
        field_simp [ne_of_gt hp0]
      rw [hpre]
      simp only [iidGeomLaw, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      ring

/-- Constructive finite-support waiting-time law with arbitrary stationary fault rate `p ∈ (0, 1/2)`
and lag-1 return probability `r_1 = u ∈ [0, 1)`. -/
noncomputable def twoRoundWaitingLaw {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u < 1) : WaitingTimeLaw :=
  let L : ℝ := (1 / p - u) / (1 - u)
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have hinv : (2 : ℝ) < 1 / p := (lt_div_iff₀ hp0).mpr (by linarith)
  have hL_gt : (2 : ℝ) < L := by
    dsimp only [L]
    rw [lt_div_iff₀ h1mu]
    nlinarith
  have hL_nonneg : 0 ≤ L := by linarith
  have hfloor_ge : 2 ≤ Nat.floor L := Nat.le_floor (by exact_mod_cast le_of_lt hL_gt)
  { pmf := fun w => (if w = 1 then u else 0) + twoPointPMF (1 - u) L w
    pmf_zero := by
      have h0L : 0 < Nat.floor L := by omega
      simp [twoPointPMF_eq_zero_of_lt h0L]
    pmf_nonneg := fun w => add_nonneg (by split_ifs <;> linarith)
      (twoPointPMF_nonneg (le_of_lt h1mu) hL_nonneg w)
    pmf_summable :=
      (summable_of_ne_finset_zero (s := {1}) fun w hw => by
        simp [Finset.mem_singleton.not.mp hw]).add (twoPointPMF_summable (1 - u) L)
    tsum_pmf := by
      have hs1 : Summable (fun w : ℕ => if w = 1 then u else 0) :=
        summable_of_ne_finset_zero (s := {1}) fun w hw => by
          simp [Finset.mem_singleton.not.mp hw]
      rw [hs1.tsum_add (twoPointPMF_summable (1 - u) L), tsum_ite_eq, twoPointPMF_tsum]
      ring
    mean_summable := by
      have hs1 : Summable (fun w : ℕ => (w : ℝ) * (if w = 1 then u else 0)) :=
        summable_of_ne_finset_zero (s := {1}) fun w hw => by
          simp [Finset.mem_singleton.not.mp hw]
      have hrew : (fun w : ℕ => (w : ℝ) * ((if w = 1 then u else 0) + twoPointPMF (1 - u) L w)) =
          (fun w : ℕ => (w : ℝ) * (if w = 1 then u else 0) + (w : ℝ) * twoPointPMF (1 - u) L w) := by
        ext w; ring
      rw [hrew]
      exact hs1.add (twoPointPMF_mean_summable (1 - u) L) }

lemma twoRoundWaitingLaw_rate {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (twoRoundWaitingLaw hp0 hp1 hu0 hu1).rate = p := by
  let L : ℝ := (1 / p - u) / (1 - u)
  have h1mu : (1 - u) ≠ 0 := ne_of_gt (sub_pos.mpr hu1)
  have hs1 : Summable (fun w : ℕ => (w : ℝ) * (if w = 1 then u else 0)) :=
    summable_of_ne_finset_zero (s := {1}) fun w hw => by
      simp [Finset.mem_singleton.not.mp hw]
  have hmean : (twoRoundWaitingLaw hp0 hp1 hu0 hu1).mean = 1 / p := by
    unfold WaitingTimeLaw.mean twoRoundWaitingLaw
    dsimp only
    have hrew : (fun w : ℕ => (w : ℝ) * ((if w = 1 then u else 0) + twoPointPMF (1 - u) L w)) =
        (fun w : ℕ => (w : ℝ) * (if w = 1 then u else 0) + (w : ℝ) * twoPointPMF (1 - u) L w) := by
      ext w; ring
    rw [hrew, hs1.tsum_add (twoPointPMF_mean_summable (1 - u) L), twoPointPMF_tsum_mean]
    have h1sum : ∑' w : ℕ, (w : ℝ) * (if w = 1 then u else 0) = u := by
      rw [tsum_eq_sum (s := {1})]
      · simp
      · intro w hw; simp [Finset.mem_singleton.not.mp hw]
    rw [h1sum]
    dsimp only [L]
    field_simp [h1mu]
    ring
  rw [WaitingTimeLaw.rate, hmean, one_div_one_div]

lemma twoRoundWaitingLaw_returnProb_one {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    returnProb (twoRoundWaitingLaw hp0 hp1 hu0 hu1).pmf 1 = u := by
  let L : ℝ := (1 / p - u) / (1 - u)
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have hinv : (2 : ℝ) < 1 / p := (lt_div_iff₀ hp0).mpr (by linarith)
  have hL_gt : (2 : ℝ) < L := by dsimp only [L]; rw [lt_div_iff₀ h1mu]; nlinarith
  have hfloor_ge : 2 ≤ Nat.floor L := Nat.le_floor (by exact_mod_cast le_of_lt hL_gt)
  rw [returnProb_one]
  unfold twoRoundWaitingLaw
  dsimp only
  rw [if_pos rfl, twoPointPMF_eq_zero_of_lt (by omega : 1 < Nat.floor L), add_zero]

/-- Existence of a genuine stationary renewal waiting-time law realizing any `(p, u)` with
`0 < p < 1/2` and `0 ≤ u < 1`. -/
theorem exists_waitingTimeLaw_rate_r1 {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ L : WaitingTimeLaw, L.rate = p ∧ returnProb L.pmf 1 = u :=
  ⟨twoRoundWaitingLaw hp0 hp1 hu0 hu1, twoRoundWaitingLaw_rate hp0 hp1 hu0 hu1,
    twoRoundWaitingLaw_returnProb_one hp0 hp1 hu0 hu1⟩

/-- Exact refractory waiting-time law of Supplementary Table S1 (`p = 1/3`, hazard
`h = (1/4, 1/3, 2/5, 2/5, …)`): `f_1 = 1/4, f_2 = 1/4, f_{k+3} = (1/5)(3/5)^k`. -/
noncomputable def tableS1RefractoryLaw : WaitingTimeLaw where
  pmf w :=
    match w with
    | 0 => 0
    | 1 => 1 / 4
    | 2 => 1 / 4
    | k + 3 => (1 / 5 : ℝ) * (3 / 5 : ℝ) ^ k
  pmf_zero := rfl
  pmf_nonneg w := by
    match w with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | k + 3 => positivity
  pmf_summable := by
    refine (summable_nat_add_iff 3).mp ?_
    exact ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)).mul_left
      (1 / 5 : ℝ)).summable
  tsum_pmf := by
    have htail : HasSum (fun k : ℕ => (1 / 5 : ℝ) * (3 / 5 : ℝ) ^ k) (1 / 2) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)).mul_left
        (1 / 5 : ℝ)
      have hval : (1 / 5 : ℝ) * (1 - (3 / 5 : ℝ))⁻¹ = 1 / 2 := by norm_num
      rwa [hval] at hg
    have hs : Summable (fun w : ℕ =>
        match w with
        | 0 => (0 : ℝ)
        | 1 => 1 / 4
        | 2 => 1 / 4
        | k + 3 => (1 / 5 : ℝ) * (3 / 5 : ℝ) ^ k) :=
      (summable_nat_add_iff 3).mp htail.summable
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hs).tsum_eq_zero_add]
    have htail_eq : ∑' k : ℕ, (match k + 1 + 1 + 1 with
        | 0 => (0 : ℝ) | 1 => 1 / 4 | 2 => 1 / 4 | m + 3 => (1 / 5 : ℝ) * (3 / 5 : ℝ) ^ m) = 1 / 2 :=
      htail.tsum_eq
    dsimp only
    rw [htail_eq]
    norm_num
  mean_summable := by
    refine (summable_nat_add_iff 3).mp ?_
    have hs1 := ((hasSum_succ_mul_geometric (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)).mul_left
      (1 / 5 : ℝ)).summable
    have hs2 := ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)).mul_left
      (2 / 5 : ℝ)).summable
    have hsum := hs1.add hs2
    have heq : (fun k : ℕ => (1 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ k) +
          (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ k) =
        fun k : ℕ => ((k + 3 : ℕ) : ℝ) * ((1 / 5 : ℝ) * (3 / 5 : ℝ) ^ k) := by
      funext k; push_cast; ring
    rwa [heq] at hsum

lemma tableS1RefractoryLaw_params :
    tableS1RefractoryLaw.rate = 1 / 3 ∧ returnProb tableS1RefractoryLaw.pmf 1 = 1 / 4 := by
  have hmean : tableS1RefractoryLaw.mean = 3 := by
    unfold WaitingTimeLaw.mean
    have hs := tableS1RefractoryLaw.mean_summable
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hs).tsum_eq_zero_add]
    have hs1 := (hasSum_succ_mul_geometric (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)).mul_left
      (1 / 5 : ℝ)
    have hs2 := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)).mul_left
      (2 / 5 : ℝ)
    have htail : HasSum (fun k : ℕ => ((k + 3 : ℕ) : ℝ) * ((1 / 5 : ℝ) * (3 / 5 : ℝ) ^ k)) (9 / 4) := by
      have h := hs1.add hs2
      have hval : (1 / 5 : ℝ) * (1 / (1 - (3 / 5 : ℝ)) ^ 2) + (2 / 5 : ℝ) * (1 - (3 / 5 : ℝ))⁻¹ = 9 / 4 := by
        norm_num
      rw [hval] at h
      have heq : (fun k : ℕ => (1 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ k) +
            (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ k) =
          fun k : ℕ => ((k + 3 : ℕ) : ℝ) * ((1 / 5 : ℝ) * (3 / 5 : ℝ) ^ k) := by
        funext k; push_cast; ring
      rwa [heq] at h
    have htail_eq : ∑' k : ℕ, ((k + 1 + 1 + 1 : ℕ) : ℝ) * tableS1RefractoryLaw.pmf (k + 1 + 1 + 1) = 9 / 4 :=
      htail.tsum_eq
    rw [htail_eq]
    simp [tableS1RefractoryLaw]
    norm_num
  refine ⟨by rw [WaitingTimeLaw.rate, hmean], ?_⟩
  rw [returnProb_one]
  rfl

/-- Exact persistent waiting-time law of Supplementary Table S1 (`p = 1/4`, `W ∈ {1, 13}` with
probabilities `3/4` and `1/4`). -/
noncomputable def tableS1PersistentLaw : WaitingTimeLaw where
  pmf w := if w = 1 then 3 / 4 else if w = 13 then 1 / 4 else 0
  pmf_zero := by norm_num
  pmf_nonneg w := by split_ifs <;> norm_num
  pmf_summable :=
    summable_of_ne_finset_zero (s := {1, 13}) fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  tsum_pmf := by
    rw [tsum_eq_sum (s := {1, 13})]
    · rw [Finset.sum_pair (by decide)]; norm_num
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  mean_summable :=
    summable_of_ne_finset_zero (s := {1, 13}) fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]

lemma tableS1PersistentLaw_params :
    tableS1PersistentLaw.rate = 1 / 4 ∧ returnProb tableS1PersistentLaw.pmf 1 = 3 / 4 := by
  have hmean : tableS1PersistentLaw.mean = 4 := by
    unfold WaitingTimeLaw.mean tableS1PersistentLaw
    dsimp only
    rw [tsum_eq_sum (s := {1, 13})]
    · rw [Finset.sum_pair (by decide)]; norm_num
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  refine ⟨by rw [WaitingTimeLaw.rate, hmean], ?_⟩
  rw [returnProb_one]
  simp [tableS1PersistentLaw]

/-! ### 2. Odd-distance repetition code & two-round trajectories -/

/-- Adjacent-pair parity check map `H : {0,1}^d → {0,1}^{d-1}` for the `d`-qubit repetition code. -/
def repSyndrome (d : ℕ) (x : Fin d → Bool) : Fin (d - 1) → Bool :=
  fun i => xor (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)

/-- Binary indicator vector `e_S : Fin d → Bool` of a qubit subset `S`. -/
def supportVec {d : ℕ} (S : Finset (Fin d)) : Fin d → Bool :=
  fun i => decide (i ∈ S)

lemma repSyndrome_eq_iff {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → Bool) :
    repSyndrome d x = repSyndrome d y ↔
      (∃ c : Bool, ∀ i : Fin d, x i = xor (y i) c) := by
  constructor
  · intro h
    refine ⟨xor (x ⟨0, hd⟩) (y ⟨0, hd⟩), ?_⟩
    intro i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      cases hx : x ⟨0, hk⟩ <;> cases hy : y ⟨0, hk⟩ <;> simp
    | succ k ih =>
      have hk1 : k < d := by omega
      have hprev := ih hk1
      have hcheck := congrFun h ⟨k, by omega⟩
      simp only [repSyndrome] at hcheck
      cases hx0 : x ⟨0, hd⟩ <;> cases hy0 : y ⟨0, hd⟩ <;>
      cases hxk : x ⟨k, hk1⟩ <;> cases hyk : y ⟨k, hk1⟩ <;>
      cases hxs : x ⟨k + 1, hk⟩ <;> cases hys : y ⟨k + 1, hk⟩ <;>
        simp_all
  · rintro ⟨c, hc⟩
    funext i
    simp only [repSyndrome, hc]
    cases y ⟨i.val, by omega⟩ <;> cases y ⟨i.val + 1, by omega⟩ <;> cases c <;> rfl

/-- Single-site two-round probabilities `(a, b, c) = (1 - 2p + pu, p(1 - u), pu)`. -/
def twoRoundA (p u : ℝ) : ℝ := 1 - 2 * p + p * u
def twoRoundB (p u : ℝ) : ℝ := p * (1 - u)
def twoRoundC (p u : ℝ) : ℝ := p * u

lemma wordProb_two_abc (p : ℝ) {r : ℕ → ℝ} (u : ℝ) (hr1 : r 1 = u) (z : Fin 2 → Bool) :
    wordProb p r z =
      match z 0, z 1 with
      | false, false => twoRoundA p u
      | true,  false => twoRoundB p u
      | false, true  => twoRoundB p u
      | true,  true  => twoRoundC p u := by
  rw [wordProb_two, hr1]
  rfl

/-- Exact two-round repeated-syndrome weights `W_I` and `W_X` (Theorem S1). -/
def switchWI (d w : ℕ) (p u : ℝ) : ℝ :=
  (twoRoundA p u) ^ (d - w) * (twoRoundC p u) ^ w +
    (twoRoundA p u) ^ w * (twoRoundC p u) ^ (d - w)

def switchWX (d : ℕ) (p u : ℝ) : ℝ :=
  2 * (twoRoundB p u) ^ d

/-- Exact trajectory summation on the repeated two-round syndrome `(H e_S, H e_S)`:
the four compatible trajectories `(e_S ⊕ c₁ 1, e_S ⊕ c₂ 1)` split into class `I`
(`c₁ = c₂`, total weight `switchWI d |S| p u`) and class `X_L` (`c₁ ≠ c₂`, total weight
`switchWX d p u`). -/
theorem repeated_syndrome_exact_weights {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin d))
    (p u : ℝ) {r : ℕ → ℝ} (hr1 : r 1 = u) :
    (∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S) ∧
        repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S) ∧
        (∀ i, xor (Z i 0) (Z i 1) = false)),
      multiWordProb p r Z) = switchWI d S.card p u ∧
    (∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S) ∧
        repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S) ∧
        (∀ i, xor (Z i 0) (Z i 1) = true)),
      multiWordProb p r Z) = switchWX d p u := by
  let compat : Bool → Bool → Fin d → Fin 2 → Bool :=
    fun c1 c2 i t => if t = 0 then xor (supportVec S i) c1 else xor (supportVec S i) c2
  have hprob_same : ∀ c : Bool,
      multiWordProb p r (compat c c) =
        if c = false then (twoRoundA p u) ^ (d - S.card) * (twoRoundC p u) ^ S.card
        else (twoRoundA p u) ^ S.card * (twoRoundC p u) ^ (d - S.card) := by
    intro c
    unfold multiWordProb
    have hfactor : ∀ i : Fin d,
        wordProb p r (compat c c i) =
          if c = false then
            (if i ∈ S then twoRoundC p u else twoRoundA p u)
          else
            (if i ∈ S then twoRoundA p u else twoRoundC p u) := by
      intro i
      rw [wordProb_two_abc p u hr1]
      by_cases hi : i ∈ S <;> cases c <;> simp [compat, supportVec, hi]
    simp_rw [hfactor]
    cases c
    · simp only [↓reduceIte, Finset.prod_ite, Finset.prod_const]
      have hcard1 : (Finset.univ.filter (fun i : Fin d => i ∈ S)).card = S.card := by
        congr 1; ext i; simp
      have hcard2 : (Finset.univ.filter (fun i : Fin d => i ∉ S)).card = d - S.card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        have hfilt : Finset.univ.filter (fun i : Fin d => i ∉ S) = Finset.univ \ S := by
          ext i; simp
        rw [hfilt]
        have hu : (Finset.univ : Finset (Fin d)).card = d := by simp
        omega
      rw [hcard1, hcard2, mul_comm]
    · simp only [Bool.true_eq_false, ↓reduceIte, Finset.prod_ite, Finset.prod_const]
      have hcard1 : (Finset.univ.filter (fun i : Fin d => i ∈ S)).card = S.card := by
        congr 1; ext i; simp
      have hcard2 : (Finset.univ.filter (fun i : Fin d => i ∉ S)).card = d - S.card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        have hfilt : Finset.univ.filter (fun i : Fin d => i ∉ S) = Finset.univ \ S := by
          ext i; simp
        rw [hfilt]
        have hu : (Finset.univ : Finset (Fin d)).card = d := by simp
        omega
      rw [hcard1, hcard2]
  have hprob_diff : ∀ c : Bool,
      multiWordProb p r (compat c (!c)) = (twoRoundB p u) ^ d := by
    intro c
    unfold multiWordProb
    have hfactor : ∀ i : Fin d, wordProb p r (compat c (!c) i) = twoRoundB p u := by
      intro i
      rw [wordProb_two_abc p u hr1]
      by_cases hi : i ∈ S <;> cases c <;> simp [compat, supportVec, hi]
    simp [hfactor]
  have hne_same : compat false false ≠ compat true true := by
    intro h
    have := congrFun (congrFun h ⟨0, hd⟩) 0
    cases supportVec S ⟨0, hd⟩ <;> simp [compat] at this
  have hne_diff : compat false true ≠ compat true false := by
    intro h
    have := congrFun (congrFun h ⟨0, hd⟩) 0
    cases supportVec S ⟨0, hd⟩ <;> simp [compat] at this
  constructor
  · have hset : Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S) ∧
        repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S) ∧
        (∀ i, xor (Z i 0) (Z i 1) = false)) = {compat false false, compat true true} := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1, hxor⟩
        rcases (repSyndrome_eq_iff hd _ _).mp h0 with ⟨c1, hc1⟩
        rcases (repSyndrome_eq_iff hd _ _).mp h1 with ⟨c2, hc2⟩
        have hc12 : c1 = c2 := by
          have hx := hxor ⟨0, hd⟩
          rw [hc1 ⟨0, hd⟩, hc2 ⟨0, hd⟩] at hx
          cases supportVec S ⟨0, hd⟩ <;> cases c1 <;> cases c2 <;> simp at hx ⊢
        subst hc12
        cases c1
        · left; funext i t; fin_cases t <;> simp [compat, hc1, hc2]
        · right; funext i t; fin_cases t <;> simp [compat, hc1, hc2]
      · rintro (rfl | rfl)
        · refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨false, fun i => by simp [compat]⟩,
            (repSyndrome_eq_iff hd _ _).mpr ⟨false, fun i => by simp [compat]⟩,
            fun i => by simp [compat]⟩
        · refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨true, fun i => by simp [compat]⟩,
            (repSyndrome_eq_iff hd _ _).mpr ⟨true, fun i => by simp [compat]⟩,
            fun i => by simp [compat]⟩
    rw [hset, Finset.sum_pair hne_same, hprob_same false, hprob_same true]
    simp [switchWI]
  · have hset : Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S) ∧
        repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S) ∧
        (∀ i, xor (Z i 0) (Z i 1) = true)) = {compat false true, compat true false} := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1, hxor⟩
        rcases (repSyndrome_eq_iff hd _ _).mp h0 with ⟨c1, hc1⟩
        rcases (repSyndrome_eq_iff hd _ _).mp h1 with ⟨c2, hc2⟩
        have hc12 : c2 = !c1 := by
          have hx := hxor ⟨0, hd⟩
          rw [hc1 ⟨0, hd⟩, hc2 ⟨0, hd⟩] at hx
          cases supportVec S ⟨0, hd⟩ <;> cases c1 <;> cases c2 <;> simp at hx ⊢
        subst hc12
        cases c1
        · left; funext i t; fin_cases t <;> simp [compat, hc1, hc2]
        · right; funext i t; fin_cases t <;> simp [compat, hc1, hc2]
      · rintro (rfl | rfl)
        · refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨false, fun i => by simp [compat]⟩,
            (repSyndrome_eq_iff hd _ _).mpr ⟨true, fun i => by simp [compat]⟩,
            fun i => by cases supportVec S i <;> simp [compat]⟩
        · refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨true, fun i => by simp [compat]⟩,
            (repSyndrome_eq_iff hd _ _).mpr ⟨false, fun i => by simp [compat]⟩,
            fun i => by cases supportVec S i <;> simp [compat]⟩
    rw [hset, Finset.sum_pair hne_diff]
    have h1 := hprob_diff false
    have h2 := hprob_diff true
    simp only [Bool.not_false, Bool.not_true] at h1 h2
    rw [h1, h2]
    unfold switchWX
    ring

/-! ### 2. Theorem S1 (`thm:switch`): i.i.d. dominance, unique root, small-`p` & large-`d` limits -/

/-- Exact memoryless i.i.d. factorization (SI Eq. (S8)):
`W_I(p, p) - W_X(p, p) = [p(1 - p)]^(2w) · [(1 - p)^(d - 2w) - p^(d - 2w)]² > 0`. -/
theorem switch_iid_identity {d w : ℕ} (hw : 2 * w < d) (p : ℝ) :
    switchWI d w p p - switchWX d p p =
      (p * (1 - p)) ^ (2 * w) * ((1 - p) ^ (d - 2 * w) - p ^ (d - 2 * w)) ^ 2 := by
  unfold switchWI switchWX twoRoundA twoRoundB twoRoundC
  have ha : 1 - 2 * p + p * p = (1 - p) ^ 2 := by ring
  have hc : p * p = p ^ 2 := by ring
  have hd1 : d - w = w + (d - 2 * w) := by omega
  have hd2 : d = 2 * w + (d - 2 * w) := by omega
  rw [hd1]
  conv_lhs => rhs; rw [hd2]
  rw [ha, hc]
  have hp1 : ((1 - p) ^ 2) ^ (w + (d - 2 * w)) = (1 - p) ^ (2 * w) * ((1 - p) ^ (d - 2 * w)) ^ 2 := by
    rw [pow_add, ← pow_mul, pow_right_comm]
  have hp2 : (p ^ 2) ^ (w + (d - 2 * w)) = p ^ (2 * w) * (p ^ (d - 2 * w)) ^ 2 := by
    rw [pow_add, ← pow_mul, pow_right_comm]
  have hp3 : ((1 - p) ^ 2) ^ w = (1 - p) ^ (2 * w) := by rw [← pow_mul]
  have hp4 : (p ^ 2) ^ w = p ^ (2 * w) := by rw [← pow_mul]
  have hp5 : (p * (1 - p)) ^ (2 * w + (d - 2 * w)) =
      (p * (1 - p)) ^ (2 * w) * (p ^ (d - 2 * w) * (1 - p) ^ (d - 2 * w)) := by
    rw [pow_add, mul_pow (a := p) (b := 1 - p) (n := d - 2 * w)]
  rw [hp1, hp2, hp3, hp4, hp5, mul_pow]
  ring

theorem switch_iid_favors_identity {d w : ℕ} (hw : 2 * w < d) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    switchWX d p p < switchWI d w p p := by
  have hsub := switch_iid_identity hw p
  have h1 : 0 < (p * (1 - p)) ^ (2 * w) := pow_pos (mul_pos hp0 (by linarith)) _
  have h2 : p ^ (d - 2 * w) < (1 - p) ^ (d - 2 * w) :=
    pow_lt_pow_left₀ (by linarith) (le_of_lt hp0) (by omega)
  have hsq : 0 < ((1 - p) ^ (d - 2 * w) - p ^ (d - 2 * w)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr h2)
  linarith [mul_pos h1 hsq]

lemma switchWI_strictMono {d w : ℕ} (hw1 : 1 ≤ w) (hw2 : 2 * w < d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (switchWI d w p) (Set.Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold switchWI twoRoundA twoRoundC
  have ha1 : 0 < 1 - 2 * p + p * u₁ := by nlinarith [hu₁.1]
  have ha_lt : 1 - 2 * p + p * u₁ < 1 - 2 * p + p * u₂ := by nlinarith
  have hc1 : 0 ≤ p * u₁ := mul_nonneg (le_of_lt hp0) hu₁.1
  have hc_lt : p * u₁ < p * u₂ := by nlinarith
  have h1 : (1 - 2 * p + p * u₁) ^ (d - w) * (p * u₁) ^ w <
      (1 - 2 * p + p * u₂) ^ (d - w) * (p * u₂) ^ w :=
    mul_lt_mul'' (pow_lt_pow_left₀ ha_lt (le_of_lt ha1) (by omega))
      (pow_lt_pow_left₀ hc_lt hc1 (by omega))
      (le_of_lt (pow_pos ha1 _)) (pow_nonneg hc1 _)
  have h2 : (1 - 2 * p + p * u₁) ^ w * (p * u₁) ^ (d - w) <
      (1 - 2 * p + p * u₂) ^ w * (p * u₂) ^ (d - w) :=
    mul_lt_mul'' (pow_lt_pow_left₀ ha_lt (le_of_lt ha1) (by omega))
      (pow_lt_pow_left₀ hc_lt hc1 (by omega))
      (le_of_lt (pow_pos ha1 _)) (pow_nonneg hc1 _)
  linarith

lemma switchWX_strictAnti {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) :
    StrictAntiOn (switchWX d p) (Set.Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold switchWX twoRoundB
  have hb2 : 0 ≤ p * (1 - u₂) := mul_nonneg (le_of_lt hp0) (sub_nonneg.mpr hu₂.2)
  have hb_lt : p * (1 - u₂) < p * (1 - u₁) := by nlinarith
  have hpow := pow_lt_pow_left₀ hb_lt hb2 (by omega : d ≠ 0)
  linarith

/-- **Theorem S1 (`thm:switch`, Existence & Uniqueness)**:
For odd-distance repetition code `d ≥ 3`, `1 ≤ w ≤ (d - 1)/2`, and `0 < p < 1/2`, there exists
a unique critical recurrence `u_* ∈ (0, p)` where `W_I = W_X`, with `X_L` optimal for
`u ∈ [0, u_*)` and `I` optimal for `u ∈ (u_*, 1]`. -/
theorem existsUnique_two_round_switch_threshold {d w : ℕ} (hw1 : 1 ≤ w) (hw2 : 2 * w < d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃! uStar : ℝ, uStar ∈ Set.Ioo 0 p ∧ switchWI d w p uStar = switchWX d p uStar := by
  let g : ℝ → ℝ := fun u => switchWI d w p u - switchWX d p u
  have hg_cont : ContinuousOn g (Set.Icc 0 p) := by
    unfold g switchWI switchWX twoRoundA twoRoundB twoRoundC
    fun_prop
  have hg_mono : StrictMonoOn g (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have h1 := switchWI_strictMono hw1 hw2 hp0 hp1 hu₁ hu₂ hlt
    have h2 := switchWX_strictAnti (d := d) (by omega) hp0 hu₁ hu₂ hlt
    dsimp only [g]
    linarith
  have hg0 : g 0 < 0 := by
    have hwi0 : switchWI d w p 0 = 0 := by
      unfold switchWI twoRoundC
      rw [mul_zero, zero_pow (by omega), zero_pow (by omega)]
      ring
    have hwx0 : 0 < switchWX d p 0 := by
      unfold switchWX twoRoundB
      simp only [sub_zero, mul_one]
      have : 0 < p ^ d := pow_pos hp0 d
      linarith
    dsimp only [g]
    linarith
  have hgp : 0 < g p := sub_pos.mpr (switch_iid_favors_identity hw2 hp0 hp1)
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g p) := ⟨le_of_lt hg0, le_of_lt hgp⟩
  rcases intermediate_value_Icc (le_of_lt hp0) hg_cont hzero_mem with ⟨uStar, huIcc, hgu⟩
  have hu_pos : 0 < uStar := lt_of_le_of_ne huIcc.1 (by rintro rfl; linarith)
  have hu_lt : uStar < p := lt_of_le_of_ne huIcc.2 (by rintro rfl; linarith)
  refine ⟨uStar, ⟨⟨hu_pos, hu_lt⟩, sub_eq_zero.mp hgu⟩, ?_⟩
  intro u' ⟨hu'Ioo, hu'eq⟩
  have hu'Icc : u' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu'Ioo.1, by linarith [hu'Ioo.2]⟩
  have huIcc1 : uStar ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu_pos, by linarith⟩
  have hgu' : g u' = 0 := sub_eq_zero.mpr hu'eq
  rcases lt_trichotomy u' uStar with hlt | rfl | hgt
  · linarith [hg_mono hu'Icc huIcc1 hlt]
  · rfl
  · linarith [hg_mono huIcc1 hu'Icc hgt]

/-- Sign regime theorem accompanying `existsUnique_two_round_switch_threshold`:
`X_L` is uniquely optimal for `u ∈ [0, u_*)` and `I` is uniquely optimal for `u ∈ (u_*, 1]`. -/
theorem two_round_switch_sign_regime {d w : ℕ} (hw1 : 1 ≤ w) (hw2 : 2 * w < d)
    {p uStar : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (huStar : uStar ∈ Set.Ioo 0 p) (heq : switchWI d w p uStar = switchWX d p uStar) :
    (∀ u ∈ Set.Ico 0 uStar, switchWI d w p u < switchWX d p u) ∧
    (∀ u ∈ Set.Ioc uStar 1, switchWX d p u < switchWI d w p u) := by
  have huIcc : uStar ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt huStar.1, by linarith [huStar.2]⟩
  constructor
  · intro u hu
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans (le_of_lt hu.2) huIcc.2⟩
    have h1 := switchWI_strictMono hw1 hw2 hp0 hp1 hu1 huIcc hu.2
    have h2 := switchWX_strictAnti (d := d) (by omega) hp0 hu1 huIcc hu.2
    linarith
  · intro u hu
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans huIcc.1 (le_of_lt hu.1), hu.2⟩
    have h1 := switchWI_strictMono hw1 hw2 hp0 hp1 huIcc hu1 hu.1
    have h2 := switchWX_strictAnti (d := d) (by omega) hp0 huIcc hu1 hu.1
    linarith

/-- Noncomputable canonical critical recurrence `u_*(p; d, w)` for `0 < p < 1/2`. -/
noncomputable def switchThreshold (d w : ℕ) (p : ℝ) : ℝ :=
  if h : 1 ≤ w ∧ 2 * w < d ∧ 0 < p ∧ p < 1 / 2 then
    (existsUnique_two_round_switch_threshold h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

lemma switchThreshold_spec {d w : ℕ} (hw1 : 1 ≤ w) (hw2 : 2 * w < d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    switchThreshold d w p ∈ Set.Ioo 0 p ∧
      switchWI d w p (switchThreshold d w p) = switchWX d p (switchThreshold d w p) := by
  unfold switchThreshold
  rw [dif_pos ⟨hw1, hw2, hp0, hp1⟩]
  exact (existsUnique_two_round_switch_threshold hw1 hw2 hp0 hp1).choose_spec.1

/-- Elementary Bernoulli lower bound `(1 - x)^n ≥ 1 - n x` for `0 ≤ x ≤ 1`. -/
lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hx0 hx1 n
    have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    calc 1 - ((n + 1 : ℕ) : ℝ) * x
        ≤ (1 - (n : ℝ) * x) * (1 - x) := by
          push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
      _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih h1mx
      _ = (1 - x) ^ (n + 1) := by rw [pow_succ]

/-- **Theorem S1 (`thm:switch`, Small-`p` Asymptotic Expansion)**:
For fixed `d ≥ 3` and `1 ≤ w < d / 2`, letting `r₀(p) = 2^(1/w) p^((d-w)/w)`,
there exists `C > 0` (explicitly `C = 3 d`) such that for all sufficiently small `p > 0`,
`|u_*(p; d, w) / r₀(p) - 1| ≤ C · p`. In particular `u_*(p; d, w) = r₀(p) [1 + O(p)]`. -/
theorem switchThreshold_small_p_asymptotic {d w : ℕ} (hw1 : 1 ≤ w) (hw2 : 2 * w < d) :
    let r0 : ℝ → ℝ := fun p => (2 : ℝ) ^ (1 / (w : ℝ)) * p ^ (((d - w : ℕ) : ℝ) / (w : ℝ))
    ∃ δ > 0, ∀ p, 0 < p → p < δ →
      |switchThreshold d w p / r0 p - 1| ≤ (3 * (d : ℝ)) * p := by
  dsimp only
  let r0 : ℝ → ℝ := fun p => (2 : ℝ) ^ (1 / (w : ℝ)) * p ^ (((d - w : ℕ) : ℝ) / (w : ℝ))
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Choose `δ` small enough so `3 d δ < 1/4`, `r0(p) < p / 2`, etc.
  let δ : ℝ := min (1 / (12 * (d : ℝ))) (1 / ((4 : ℝ) ^ w))
  have hδpos : 0 < δ := by positivity
  refine ⟨δ, hδpos, fun p hp0 hpδ => ?_⟩
  have hp_12d : p < 1 / (12 * (d : ℝ)) := lt_of_lt_of_le hpδ (min_le_left _ _)
  have hp_4w : p < 1 / ((4 : ℝ) ^ w) := lt_of_lt_of_le hpδ (min_le_right _ _)
  have hp12 : p < 1 / 2 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
    have h12d : 2 < 12 * (d : ℝ) := by linarith
    have : 1 / (12 * (d : ℝ)) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) h12d
    linarith
  have hr0_pos : 0 < r0 p := by
    dsimp only [r0]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hp0 _)
  have hr0_pow : (r0 p) ^ w = 2 * p ^ (d - w) := by
    dsimp only [r0]
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast (p ^ _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt hp0)]
    have h1 : 1 / (w : ℝ) * (w : ℝ) = 1 := by field_simp [ne_of_gt hwpos]
    have h2 : ((d - w : ℕ) : ℝ) / (w : ℝ) * (w : ℝ) = ((d - w : ℕ) : ℝ) := by
      field_simp [ne_of_gt hwpos]
    rw [h1, h2, Real.rpow_one, Real.rpow_natCast]
  -- Show `r0 p ≤ p / 2` (so `r0 p * (1 + 3 d p) < p < 1`).
  have hr0_le_half_p : r0 p ≤ p / 2 := by
    have hpow_le : (r0 p) ^ w ≤ (p / 2) ^ w := by
      rw [hr0_pow, div_pow]
      have hsub : d - w = w + (d - 2 * w) := by omega
      rw [hsub, pow_add]
      have hge1 : 1 ≤ d - 2 * w := by omega
      have hp_le1 : p ≤ 1 := by linarith
      have hp_pow : p ^ (d - 2 * w) ≤ p := by
        calc p ^ (d - 2 * w) ≤ p ^ 1 := pow_le_pow_of_le_one (le_of_lt hp0) hp_le1 hge1
          _ = p := pow_one p
      have h4w_pos : (0 : ℝ) < (4 : ℝ) ^ w := by positivity
      have hp4 : p * (4 : ℝ) ^ w < 1 := by
        have := (lt_div_iff₀ h4w_pos).mp hp_4w
        linarith
      have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      have h2_le_2w : (2 : ℝ) ≤ (2 : ℝ) ^ w := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hw1
      have hpw_pos : 0 < p ^ w := pow_pos hp0 w
      rw [le_div_iff₀ h2w_pos]
      have h2p : 2 * p * (2 : ℝ) ^ w ≤ 1 := by
        have h4eq : (4 : ℝ) ^ w = (2 : ℝ) ^ w * (2 : ℝ) ^ w := by
          rw [← mul_pow]; norm_num
        have h2le : 2 * (2 : ℝ) ^ w ≤ (4 : ℝ) ^ w := by
          rw [h4eq]
          exact mul_le_mul_of_nonneg_right h2_le_2w (le_of_lt h2w_pos)
        calc 2 * p * (2 : ℝ) ^ w = p * (2 * (2 : ℝ) ^ w) := by ring
          _ ≤ p * (4 : ℝ) ^ w := mul_le_mul_of_nonneg_left h2le (le_of_lt hp0)
          _ ≤ 1 := le_of_lt hp4
      calc 2 * (p ^ w * p ^ (d - 2 * w)) * (2 : ℝ) ^ w
          = p ^ w * (2 * p ^ (d - 2 * w) * (2 : ℝ) ^ w) := by ring
        _ ≤ p ^ w * (2 * p * (2 : ℝ) ^ w) := by gcongr
        _ ≤ p ^ w * 1 := mul_le_mul_of_nonneg_left h2p (le_of_lt hpw_pos)
        _ = p ^ w := mul_one _
    exact le_of_pow_le_pow_left₀ (by omega : w ≠ 0) (by linarith) hpow_le
  have hspec := switchThreshold_spec hw1 hw2 hp0 hp12
  have hreg := two_round_switch_sign_regime hw1 hw2 hp0 hp12 hspec.1 hspec.2
  have h3dp : 3 * (d : ℝ) * p < 1 / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * (d : ℝ))).mp hp_12d
    linarith
  -- Lower comparison: `uLo = r0 p * (1 - 3 d p)` satisfies `W_I(uLo) < W_X(uLo)`.
  let uLo := r0 p * (1 - 3 * (d : ℝ) * p)
  have huLo_nn : 0 ≤ uLo := mul_nonneg (le_of_lt hr0_pos) (by linarith)
  have huLo_le_p : uLo ≤ p := by
    dsimp only [uLo]
    have h1m : 1 - 3 * (d : ℝ) * p ≤ 1 := by linarith [mul_pos hdpos hp0]
    calc r0 p * (1 - 3 * (d : ℝ) * p) ≤ r0 p * 1 := mul_le_mul_of_nonneg_left h1m (le_of_lt hr0_pos)
      _ = r0 p := mul_one _
      _ ≤ p / 2 := hr0_le_half_p
      _ ≤ p := by linarith
  have hlo_lt : switchWI d w p uLo < switchWX d p uLo := by
    have hpw : 0 < p ^ w := pow_pos hp0 w
    have hWX_ge : 2 * p ^ d * (1 - (d : ℝ) * p) ≤ switchWX d p uLo := by
      unfold switchWX twoRoundB
      rw [mul_pow]
      have h1 : 1 - p ≤ 1 - uLo := by linarith
      have h2 : 1 - (d : ℝ) * p ≤ (1 - p) ^ d :=
        one_sub_mul_le_one_sub_pow (le_of_lt hp0) (by linarith) d
      have h3 : (1 - p) ^ d ≤ (1 - uLo) ^ d :=
        pow_le_pow_left₀ (by linarith) h1 d
      have h23 : 1 - (d : ℝ) * p ≤ (1 - uLo) ^ d := le_trans h2 h3
      have hpd : 0 ≤ 2 * p ^ d := by positivity
      calc 2 * p ^ d * (1 - (d : ℝ) * p)
          ≤ 2 * p ^ d * (1 - uLo) ^ d := mul_le_mul_of_nonneg_left h23 hpd
        _ = 2 * (p ^ d * (1 - uLo) ^ d) := by ring
    have ha_le1 : twoRoundA p uLo ≤ 1 := by
      unfold twoRoundA; nlinarith
    have ha_pos : 0 < twoRoundA p uLo := by
      unfold twoRoundA; nlinarith
    have hWI_le : switchWI d w p uLo ≤ p ^ w * uLo ^ w * (1 + p) := by
      unfold switchWI twoRoundC
      rw [mul_pow p uLo w, mul_pow p uLo (d - w)]
      have hpwu_nn : 0 ≤ p ^ w * uLo ^ w := mul_nonneg (le_of_lt hpw) (pow_nonneg huLo_nn w)
      have hterm1 : (twoRoundA p uLo) ^ (d - w) * (p ^ w * uLo ^ w) ≤ p ^ w * uLo ^ w := by
        have hle1 : (twoRoundA p uLo) ^ (d - w) ≤ 1 :=
          pow_le_one₀ (le_of_lt ha_pos) ha_le1
        calc (twoRoundA p uLo) ^ (d - w) * (p ^ w * uLo ^ w)
            ≤ 1 * (p ^ w * uLo ^ w) := mul_le_mul_of_nonneg_right hle1 hpwu_nn
          _ = p ^ w * uLo ^ w := one_mul _
      have hterm2 : (twoRoundA p uLo) ^ w * (p ^ (d - w) * uLo ^ (d - w)) ≤
          p ^ w * uLo ^ w * p := by
        have hle1 : (twoRoundA p uLo) ^ w ≤ 1 := pow_le_one₀ (le_of_lt ha_pos) ha_le1
        have hsub : d - w = w + (d - 2 * w) := by omega
        rw [hsub, pow_add, pow_add]
        have hpu_nn : 0 ≤ p * uLo := mul_nonneg (le_of_lt hp0) huLo_nn
        have hpu_le : (p * uLo) ^ (d - 2 * w) ≤ p := by
          have hpu1 : p * uLo ≤ p := by
            calc p * uLo ≤ p * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hp0)
              _ = p := mul_one p
          calc (p * uLo) ^ (d - 2 * w) ≤ (p * uLo) ^ 1 :=
                pow_le_pow_of_le_one hpu_nn (by linarith) (by omega)
            _ = p * uLo := pow_one _
            _ ≤ p := hpu1
        have hmul_eq : p ^ w * p ^ (d - 2 * w) * (uLo ^ w * uLo ^ (d - 2 * w)) =
            p ^ w * uLo ^ w * (p * uLo) ^ (d - 2 * w) := by
          rw [mul_pow p uLo]; ring
        rw [hmul_eq]
        have h1 : p ^ w * uLo ^ w * (p * uLo) ^ (d - 2 * w) ≤ p ^ w * uLo ^ w * p :=
          mul_le_mul_of_nonneg_left hpu_le hpwu_nn
        have h2 : (twoRoundA p uLo) ^ w * (p ^ w * uLo ^ w * (p * uLo) ^ (d - 2 * w)) ≤
            1 * (p ^ w * uLo ^ w * (p * uLo) ^ (d - 2 * w)) :=
          mul_le_mul_of_nonneg_right hle1 (mul_nonneg hpwu_nn (pow_nonneg hpu_nn _))
        linarith
      linarith
    have huLo_pow : p ^ w * uLo ^ w = 2 * p ^ d * (1 - 3 * (d : ℝ) * p) ^ w := by
      dsimp only [uLo]
      rw [mul_pow, hr0_pow]
      have hd_eq : w + (d - w) = d := by omega
      calc p ^ w * (2 * p ^ (d - w) * (1 - 3 * (d : ℝ) * p) ^ w)
          = 2 * (p ^ w * p ^ (d - w)) * (1 - 3 * (d : ℝ) * p) ^ w := by ring
        _ = 2 * p ^ d * (1 - 3 * (d : ℝ) * p) ^ w := by rw [← pow_add, hd_eq]
    have hpow_le_lin : (1 - 3 * (d : ℝ) * p) ^ w ≤ 1 - 3 * (d : ℝ) * p :=
      calc (1 - 3 * (d : ℝ) * p) ^ w ≤ (1 - 3 * (d : ℝ) * p) ^ 1 :=
            pow_le_pow_of_le_one (by linarith) (by linarith [mul_pos hdpos hp0]) hw1
        _ = 1 - 3 * (d : ℝ) * p := pow_one _
    have hstrict : (1 - 3 * (d : ℝ) * p) * (1 + p) < 1 - (d : ℝ) * p := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
      have h1 : (1 - 3 * (d : ℝ) * p) * (1 + p) - (1 - (d : ℝ) * p) =
          p * (1 - 2 * (d : ℝ) - 3 * (d : ℝ) * p) := by ring
      have hneg : 1 - 2 * (d : ℝ) - 3 * (d : ℝ) * p < 0 := by linarith [mul_pos hdpos hp0]
      nlinarith [mul_neg_of_pos_of_neg hp0 hneg]
    have hpd : 0 < 2 * p ^ d := by positivity
    calc switchWI d w p uLo
        ≤ p ^ w * uLo ^ w * (1 + p) := hWI_le
      _ = 2 * p ^ d * ((1 - 3 * (d : ℝ) * p) ^ w * (1 + p)) := by rw [huLo_pow]; ring
      _ ≤ 2 * p ^ d * ((1 - 3 * (d : ℝ) * p) * (1 + p)) := by gcongr
      _ < 2 * p ^ d * (1 - (d : ℝ) * p) := mul_lt_mul_of_pos_left hstrict hpd
      _ ≤ switchWX d p uLo := hWX_ge
  have huLo_lt : uLo < switchThreshold d w p := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hspec; linarith
    · have := hreg.2 uLo ⟨hgt, by linarith⟩
      linarith
  -- Upper comparison: `uHi = r0 p * (1 + 3 d p)` satisfies `W_X(uHi) < W_I(uHi)`.
  let uHi := r0 p * (1 + 3 * (d : ℝ) * p)
  have huHi_nn : 0 ≤ uHi := mul_nonneg (le_of_lt hr0_pos) (by positivity)
  have huHi_le_1 : uHi ≤ 1 := by
    dsimp only [uHi]
    have h1 : 1 + 3 * (d : ℝ) * p ≤ 2 := by linarith
    calc r0 p * (1 + 3 * (d : ℝ) * p) ≤ (p / 2) * 2 :=
          mul_le_mul hr0_le_half_p h1 (by positivity) (by linarith)
      _ = p := by ring
      _ ≤ 1 := by linarith
  have hhi_gt : switchWX d p uHi < switchWI d w p uHi := by
    have hWX_le : switchWX d p uHi ≤ 2 * p ^ d := by
      unfold switchWX twoRoundB
      rw [mul_pow]
      have h1 : (1 - uHi) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hpd_nn : 0 ≤ 2 * p ^ d := by positivity
      calc 2 * (p ^ d * (1 - uHi) ^ d) = (2 * p ^ d) * (1 - uHi) ^ d := by ring
        _ ≤ (2 * p ^ d) * 1 := mul_le_mul_of_nonneg_left h1 hpd_nn
        _ = 2 * p ^ d := mul_one _
    have ha_ge : 1 - 2 * p ≤ twoRoundA p uHi := by
      unfold twoRoundA; linarith [mul_nonneg (le_of_lt hp0) huHi_nn]
    have ha_pow_ge : 1 - 2 * (d : ℝ) * p ≤ (twoRoundA p uHi) ^ (d - w) := by
      have h1 : 1 - ((d - w : ℕ) : ℝ) * (2 * p) ≤ (1 - 2 * p) ^ (d - w) :=
        one_sub_mul_le_one_sub_pow (by linarith) (by linarith) (d - w)
      have h2 : (1 - 2 * p) ^ (d - w) ≤ (twoRoundA p uHi) ^ (d - w) :=
        pow_le_pow_left₀ (by linarith) ha_ge (d - w)
      have hdw : ((d - w : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d w
      have hmul : ((d - w : ℕ) : ℝ) * (2 * p) ≤ (d : ℝ) * (2 * p) :=
        mul_le_mul_of_nonneg_right hdw (by linarith)
      linarith
    have hWI_ge : (1 - 2 * (d : ℝ) * p) * (p ^ w * uHi ^ w) ≤ switchWI d w p uHi := by
      unfold switchWI twoRoundC
      rw [mul_pow p uHi w]
      have ha_nn : 0 ≤ twoRoundA p uHi := by linarith
      have hterm2_nn : 0 ≤ (twoRoundA p uHi) ^ w * (p * uHi) ^ (d - w) := by positivity
      have hmul : (1 - 2 * (d : ℝ) * p) * (p ^ w * uHi ^ w) ≤
          (twoRoundA p uHi) ^ (d - w) * (p ^ w * uHi ^ w) :=
        mul_le_mul_of_nonneg_right ha_pow_ge (by positivity)
      linarith
    have huHi_pow : p ^ w * uHi ^ w = 2 * p ^ d * (1 + 3 * (d : ℝ) * p) ^ w := by
      dsimp only [uHi]
      rw [mul_pow, hr0_pow]
      have hd_eq : w + (d - w) = d := by omega
      calc p ^ w * (2 * p ^ (d - w) * (1 + 3 * (d : ℝ) * p) ^ w)
          = 2 * (p ^ w * p ^ (d - w)) * (1 + 3 * (d : ℝ) * p) ^ w := by ring
        _ = 2 * p ^ d * (1 + 3 * (d : ℝ) * p) ^ w := by rw [← pow_add, hd_eq]
    have hpow_ge_lin : 1 + 3 * (d : ℝ) * p ≤ (1 + 3 * (d : ℝ) * p) ^ w := by
      calc 1 + 3 * (d : ℝ) * p = (1 + 3 * (d : ℝ) * p) ^ 1 := (pow_one _).symm
        _ ≤ (1 + 3 * (d : ℝ) * p) ^ w :=
            pow_le_pow_right₀ (by linarith [mul_pos hdpos hp0]) hw1
    have hstrict : 1 < (1 - 2 * (d : ℝ) * p) * (1 + 3 * (d : ℝ) * p) := by
      have h1 : (1 - 2 * (d : ℝ) * p) * (1 + 3 * (d : ℝ) * p) - 1 =
          ((d : ℝ) * p) * (1 - 6 * (d : ℝ) * p) := by ring
      have hpos : 0 < ((d : ℝ) * p) * (1 - 6 * (d : ℝ) * p) :=
        mul_pos (mul_pos hdpos hp0) (by linarith)
      linarith
    have hpd : 0 < 2 * p ^ d := by positivity
    calc switchWX d p uHi
        ≤ 2 * p ^ d := hWX_le
      _ < 2 * p ^ d * ((1 - 2 * (d : ℝ) * p) * (1 + 3 * (d : ℝ) * p)) := by
          simpa using mul_lt_mul_of_pos_left hstrict hpd
      _ ≤ 2 * p ^ d * ((1 - 2 * (d : ℝ) * p) * (1 + 3 * (d : ℝ) * p) ^ w) := by
          have h1m2dp : 0 ≤ 1 - 2 * (d : ℝ) * p := by linarith
          gcongr
      _ = (1 - 2 * (d : ℝ) * p) * (p ^ w * uHi ^ w) := by rw [huHi_pow]; ring
      _ ≤ switchWI d w p uHi := hWI_ge
  have huHi_gt : switchThreshold d w p < uHi := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hspec; linarith
    · have := hreg.1 uHi ⟨by positivity, hlt⟩
      linarith
  rw [abs_le]
  constructor
  · have h1 : 1 - 3 * (d : ℝ) * p < switchThreshold d w p / r0 p := by
      rw [lt_div_iff₀ hr0_pos]; linarith
    linarith
  · have h2 : switchThreshold d w p / r0 p < 1 + 3 * (d : ℝ) * p := by
      rw [div_lt_iff₀ hr0_pos]; linarith
    linarith

/-- Exact half-distance (`w = m`, `d = 2m + 1`) switching equation `(ac / b²)^m = 2b / (a + c)`. -/
theorem half_distance_switch_eq_iff {m : ℕ} {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    switchWI (2 * m + 1) m p u = switchWX (2 * m + 1) p u ↔
      (twoRoundA p u * twoRoundC p u / (twoRoundB p u) ^ 2) ^ m =
        2 * twoRoundB p u / (twoRoundA p u + twoRoundC p u) := by
  have hb : 0 < twoRoundB p u := mul_pos hp0 (sub_pos.mpr hu1)
  have ha : 0 < twoRoundA p u := by unfold twoRoundA; nlinarith
  have hc : 0 ≤ twoRoundC p u := mul_nonneg (le_of_lt hp0) hu0
  have hac : 0 < twoRoundA p u + twoRoundC p u := by linarith
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  unfold switchWI switchWX
  rw [hsub]
  have hfac : (twoRoundA p u) ^ (m + 1) * (twoRoundC p u) ^ m +
      (twoRoundA p u) ^ m * (twoRoundC p u) ^ (m + 1) =
      (twoRoundA p u * twoRoundC p u) ^ m * (twoRoundA p u + twoRoundC p u) := by
    rw [mul_pow, pow_succ, pow_succ]; ring
  have hpowb : (twoRoundB p u) ^ (2 * m + 1) = ((twoRoundB p u) ^ 2) ^ m * twoRoundB p u := by
    rw [pow_succ, pow_mul]
  rw [hfac, hpowb, div_pow]
  have hb2m : ((twoRoundB p u) ^ 2) ^ m ≠ 0 := pow_ne_zero m (pow_ne_zero 2 (ne_of_gt hb))
  have hac_ne : twoRoundA p u + twoRoundC p u ≠ 0 := ne_of_gt hac
  constructor <;> intro h
  · field_simp [hb2m, hac_ne]
    linarith
  · field_simp [hb2m, hac_ne] at h
    linarith

/-- **Theorem S1 (`thm:switch`, Small-`p` Corollaries for `w = 1` and half-distance `w = m`)**:
1. Single-site support (`w = 1`, `d ≥ 3`): `u_*(p; d, 1) / p = 2 p^(d - 2) [1 + O(p)]`.
2. Half-distance support (`w = m`, `d = 2m + 1`, `m ≥ 1`): `u_*(p; 2m+1, m) / p = (2p)^(1/m) [1 + O(p)]`. -/
theorem switchThreshold_small_p_corollaries :
    (∀ d : ℕ, 3 ≤ d →
      ∃ δ > 0, ∀ p, 0 < p → p < δ →
        |(switchThreshold d 1 p / p) / (2 * p ^ (d - 2)) - 1| ≤ (3 * (d : ℝ)) * p) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ δ > 0, ∀ p, 0 < p → p < δ →
        |(switchThreshold (2 * m + 1) m p / p) / ((2 * p) ^ (1 / (m : ℝ))) - 1| ≤
          (3 * ((2 * m + 1 : ℕ) : ℝ)) * p) := by
  constructor
  · intro d hd
    rcases switchThreshold_small_p_asymptotic (d := d) (w := 1) le_rfl (by omega) with
      ⟨δ, hδ, hbound⟩
    refine ⟨δ, hδ, fun p hp0 hpδ => ?_⟩
    have h := hbound p hp0 hpδ
    dsimp only at h
    have hr0 : (2 : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) * p ^ (((d - 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) =
        p * (2 * p ^ (d - 2)) := by
      simp only [Nat.cast_one, div_one, Real.rpow_one, Real.rpow_natCast]
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      rw [hd1, pow_succ]; ring
    rw [hr0, ← div_div] at h
    exact h
  · intro m hm
    rcases switchThreshold_small_p_asymptotic (d := 2 * m + 1) (w := m) hm (by omega) with
      ⟨δ, hδ, hbound⟩
    refine ⟨δ, hδ, fun p hp0 hpδ => ?_⟩
    have h := hbound p hp0 hpδ
    dsimp only at h
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr0 : (2 : ℝ) ^ (1 / (m : ℝ)) * p ^ (((2 * m + 1 - m : ℕ) : ℝ) / (m : ℝ)) =
        p * (2 * p) ^ (1 / (m : ℝ)) := by
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one, add_div, div_self (ne_of_gt hmpos),
        Real.rpow_add hp0, Real.rpow_one, Real.mul_rpow (by norm_num) (le_of_lt hp0)]
      ring
    rw [hr0, ← div_div] at h
    exact h

/-- **Theorem S1 (`thm:switch`, Large-Distance Limit at Fixed `p`, from below)**:
For fixed `p ∈ (0, 1/2)`, the half-distance critical recurrence `u_*(p; 2m + 1, m)` converges
to `p` strictly from below (`𝓝[<] p`) as `m → ∞`. -/
theorem switchThreshold_half_distance_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Tendsto (fun m : ℕ => switchThreshold (2 * m + 1) m p) atTop (𝓝[<] p) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let u0 : ℝ := max (p / 2) (p - ε / 2)
    have hu0_pos : 0 < u0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hu0_lt : u0 < p := max_lt (by linarith) (by linarith)
    have hu0_close : p - ε < u0 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hb : 0 < twoRoundB p u0 := mul_pos hp0 (by linarith)
    have ha : 0 < twoRoundA p u0 := by unfold twoRoundA; nlinarith
    have hc : 0 < twoRoundC p u0 := mul_pos hp0 hu0_pos
    have hratio_lt : twoRoundA p u0 * twoRoundC p u0 / (twoRoundB p u0) ^ 2 < 1 := by
      rw [div_lt_one (pow_pos hb 2)]
      have hdiff : twoRoundA p u0 * twoRoundC p u0 - (twoRoundB p u0) ^ 2 =
          p * (u0 - p) := by unfold twoRoundA twoRoundB twoRoundC; ring
      nlinarith
    have hratio_nn : 0 ≤ twoRoundA p u0 * twoRoundC p u0 / (twoRoundB p u0) ^ 2 := by positivity
    have htgt : 0 < 2 * twoRoundB p u0 / (twoRoundA p u0 + twoRoundC p u0) := by positivity
    have hpow0 : Tendsto (fun m : ℕ => (twoRoundA p u0 * twoRoundC p u0 / (twoRoundB p u0) ^ 2) ^ m)
        atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
    rcases (Metric.tendsto_atTop.mp hpow0) _ htgt with ⟨N, hN⟩
    refine ⟨max N 1, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hmN : N ≤ m := le_trans (le_max_left _ _) hm
    have hspec := switchThreshold_spec (d := 2 * m + 1) hm1 (by omega) hp0 hp1
    have hreg := two_round_switch_sign_regime (d := 2 * m + 1) hm1 (by omega) hp0 hp1 hspec.1 hspec.2
    have hpow_small : (twoRoundA p u0 * twoRoundC p u0 / (twoRoundB p u0) ^ 2) ^ m <
        2 * twoRoundB p u0 / (twoRoundA p u0 + twoRoundC p u0) := by
      have hd := hN m hmN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nn m)] at hd
      exact hd
    have hWI_lt_WX : switchWI (2 * m + 1) m p u0 < switchWX (2 * m + 1) p u0 := by
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      unfold switchWI switchWX
      rw [hsub]
      have hfac : (twoRoundA p u0) ^ (m + 1) * (twoRoundC p u0) ^ m +
          (twoRoundA p u0) ^ m * (twoRoundC p u0) ^ (m + 1) =
          (twoRoundA p u0 * twoRoundC p u0) ^ m * (twoRoundA p u0 + twoRoundC p u0) := by
        rw [mul_pow, pow_succ, pow_succ]; ring
      have hpowb : (twoRoundB p u0) ^ (2 * m + 1) = ((twoRoundB p u0) ^ 2) ^ m * twoRoundB p u0 := by
        rw [pow_succ, pow_mul]
      rw [hfac, hpowb]
      rw [div_pow, div_lt_div_iff₀ (pow_pos (pow_pos hb 2) m) (by linarith)] at hpow_small
      linarith
    have hu0_lt_star : u0 < switchThreshold (2 * m + 1) m p := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [heq] at hspec; linarith
      · have := hreg.2 u0 ⟨hgt, by linarith⟩
        linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hspec.1.2]
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (switchThreshold_spec (d := 2 * m + 1) hm (by omega) hp0 hp1).1.2

/-- **Theorem S1 (`thm:switch`, Full Waiting-Time-Law Realization)**:
For any odd-distance repetition code `d ≥ 3`, support `S` with `1 ≤ |S| < d / 2`, rate
`p ∈ (0, 1/2)`, and recurrence `u ∈ [0, 1)`, there exists a genuine stationary renewal
`WaitingTimeLaw` with `L.rate = p` and `returnProb L.pmf 1 = u` whose exact two-round
repeated-syndrome coset sums strictly favor `X_L` for `u < u_*(p; d, |S|)` and `I` for
`u > u_*(p; d, |S|)` (and strictly favor `I` for `iidGeomLaw hp0`). -/
theorem theorem_S1_waitingTimeLaw_realization {d : ℕ} (S : Finset (Fin d))
    (hw1 : 1 ≤ S.card) (hw2 : 2 * S.card < d) {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    let L := twoRoundWaitingLaw hp0 hp1 hu0 hu1
    let WI (law : WaitingTimeLaw) : ℝ :=
      ∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
          repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S) ∧
          repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S) ∧
          (∀ i, xor (Z i 0) (Z i 1) = false)),
        multiWordProb law.rate (returnProb law.pmf) Z
    let WX (law : WaitingTimeLaw) : ℝ :=
      ∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
          repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S) ∧
          repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S) ∧
          (∀ i, xor (Z i 0) (Z i 1) = true)),
        multiWordProb law.rate (returnProb law.pmf) Z
    L.rate = p ∧ returnProb L.pmf 1 = u ∧
    (u < switchThreshold d S.card p → WI L < WX L) ∧
    (switchThreshold d S.card p < u → WX L < WI L) ∧
    WX (iidGeomLaw hp0 (by linarith)) < WI (iidGeomLaw hp0 (by linarith)) := by
  dsimp only
  have hrate := twoRoundWaitingLaw_rate hp0 hp1 hu0 hu1
  have hr1 := twoRoundWaitingLaw_returnProb_one hp0 hp1 hu0 hu1
  have hw := repeated_syndrome_exact_weights (by omega : 1 ≤ d) S p u hr1
  have hspec := switchThreshold_spec hw1 hw2 hp0 hp1
  have hreg := two_round_switch_sign_regime hw1 hw2 hp0 hp1 hspec.1 hspec.2
  have hiid_rate := iidGeomLaw_rate hp0 (by linarith : p < 1)
  have hiid_r1 := iidGeomLaw_returnProb hp0 (by linarith : p < 1) 1 le_rfl
  have hwiid := repeated_syndrome_exact_weights (by omega : 1 ≤ d) S p p hiid_r1
  refine ⟨hrate, hr1, ?_, ?_, ?_⟩
  · intro hlt
    rw [hrate, hw.1, hw.2]
    exact hreg.1 u ⟨hu0, hlt⟩
  · intro hgt
    rw [hrate, hw.1, hw.2]
    exact hreg.2 u ⟨hgt, le_of_lt hu1⟩
  · rw [hiid_rate, hwiid.1, hwiid.2]
    exact switch_iid_favors_identity hw2 hp0 hp1

/-! ### 3. SI Section A.3 (`supp:note5`): Persistent-recurrence reversal & 3-round extension -/

/-- Exact split-syndrome weights `W_rep = b^(m+1)(a^m + c^m)` and `W_comp = b^m(a c^m + a^m c)`. -/
def splitWRep (m : ℕ) (a b c : ℝ) : ℝ := b ^ (m + 1) * (a ^ m + c ^ m)
def splitWComp (m : ℕ) (a b c : ℝ) : ℝ := b ^ m * (a * c ^ m + a ^ m * c)

/-- Exact two-round trajectory summation over all compatible trajectories on the split syndrome
`(H e_{S₁}, H e_{S₂})` for a partition `Fin (2m+1) = S₁ ⊔ S₂ ⊔ R` with `|S₁| = |R| = m, |S₂| = 1`
(SI Section A.3): the four compatible trajectories split into terminal frame `e_{S₁ ∪ S₂}` (weight
`W_rep`) and complementary terminal frame `e_R` (weight `W_comp`). -/
theorem split_syndrome_two_round_weights {m : ℕ} (S₁ S₂ : Finset (Fin (2 * m + 1)))
    (hdisj : Disjoint S₁ S₂) (hS1 : S₁.card = m) (hS2 : S₂.card = 1)
    (p u : ℝ) {r : ℕ → ℝ} (hr1 : r 1 = u) :
    let d := 2 * m + 1
    let R : Finset (Fin d) := Finset.univ \ (S₁ ∪ S₂)
    (∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
        repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S₂) ∧
        (fun i => xor (Z i 0) (Z i 1)) = supportVec (S₁ ∪ S₂)),
      multiWordProb p r Z) = splitWRep m (twoRoundA p u) (twoRoundB p u) (twoRoundC p u) ∧
    (∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
        repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S₂) ∧
        (fun i => xor (Z i 0) (Z i 1)) = supportVec R),
      multiWordProb p r Z) = splitWComp m (twoRoundA p u) (twoRoundB p u) (twoRoundC p u) := by
  dsimp only
  let d := 2 * m + 1
  have hd : 1 ≤ d := by omega
  let R : Finset (Fin d) := Finset.univ \ (S₁ ∪ S₂)
  have hS12 : (S₁ ∪ S₂).card = m + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hS1, hS2]
  have hRcard : R.card = m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S₁ ∪ S₂))
    have hu : (Finset.univ : Finset (Fin d)).card = 2 * m + 1 := by simp [d]
    dsimp only [R]; omega
  obtain ⟨i₀, hi₀S2⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hi₀S1 : i₀ ∉ S₁ := Finset.disjoint_right.mp hdisj hi₀S2
  have hi₀U : i₀ ∈ S₁ ∪ S₂ := Finset.mem_union_right _ hi₀S2
  have hi₀R : i₀ ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hi₀U
  let compat (c1 c2 : Bool) : Fin d → Fin 2 → Bool :=
    fun i t => if t = 0 then xor (supportVec S₁ i) c1 else xor (supportVec S₂ i) c2
  have hterm_xor : ∀ i : Fin d,
      xor (supportVec S₁ i) (supportVec S₂ i) = supportVec (S₁ ∪ S₂) i := by
    intro i
    by_cases h1 : i ∈ S₁
    · have h2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj h1
      simp [supportVec, h1, h2]
    · by_cases h2 : i ∈ S₂ <;> simp [supportVec, h1, h2]
  have hterm_comp : ∀ i : Fin d, (!(supportVec (S₁ ∪ S₂) i)) = supportVec R i := by
    intro i
    by_cases h : i ∈ S₁ ∪ S₂ <;> simp [supportVec, R, h]
  have hpart : ∀ (f : Fin d → ℝ),
      (∏ i : Fin d, f i) = (∏ i ∈ S₁, f i) * (∏ i ∈ S₂, f i) * (∏ i ∈ R, f i) := by
    intro f
    have hu : (Finset.univ : Finset (Fin d)) = (S₁ ∪ S₂) ∪ R := by ext i; simp [R]
    rw [hu, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union hdisj]
  have heval : ∀ c1 c2 : Bool,
      multiWordProb p r (compat c1 c2) =
        (∏ _i ∈ S₁, wordProb p r (fun t : Fin 2 => if t = 0 then xor true c1 else xor false c2)) *
        (∏ _i ∈ S₂, wordProb p r (fun t : Fin 2 => if t = 0 then xor false c1 else xor true c2)) *
        (∏ _i ∈ R, wordProb p r (fun t : Fin 2 => if t = 0 then xor false c1 else xor false c2)) := by
    intro c1 c2
    unfold multiWordProb
    rw [hpart]
    have h1 : (∏ i ∈ S₁, wordProb p r (compat c1 c2 i)) =
        ∏ _i ∈ S₁, wordProb p r (fun t : Fin 2 => if t = 0 then xor true c1 else xor false c2) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi
      exact congrArg (wordProb p r) (funext fun t => by by_cases ht : t = 0 <;> simp [compat, supportVec, ht, hi, hi2])
    have h2 : (∏ i ∈ S₂, wordProb p r (compat c1 c2 i)) =
        ∏ _i ∈ S₂, wordProb p r (fun t : Fin 2 => if t = 0 then xor false c1 else xor true c2) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
      exact congrArg (wordProb p r) (funext fun t => by by_cases ht : t = 0 <;> simp [compat, supportVec, ht, hi, hi1])
    have h3 : (∏ i ∈ R, wordProb p r (compat c1 c2 i)) =
        ∏ _i ∈ R, wordProb p r (fun t : Fin 2 => if t = 0 then xor false c1 else xor false c2) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : i ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp hi).2
      have hi1 : i ∉ S₁ := fun h => hnot (Finset.mem_union_left _ h)
      have hi2 : i ∉ S₂ := fun h => hnot (Finset.mem_union_right _ h)
      exact congrArg (wordProb p r) (funext fun t => by by_cases ht : t = 0 <;> simp [compat, supportVec, ht, hi1, hi2])
    rw [h1, h2, h3]
  have hne_same : compat false false ≠ compat true true := by
    intro h
    have := congrFun (congrFun h i₀) 0
    simp [compat, supportVec, hi₀S1] at this
  have hne_diff : compat false true ≠ compat true false := by
    intro h
    have := congrFun (congrFun h i₀) 0
    simp [compat, supportVec, hi₀S1] at this
  constructor
  · have hset : Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
        repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S₂) ∧
        (fun i => xor (Z i 0) (Z i 1)) = supportVec (S₁ ∪ S₂)) =
        {compat false false, compat true true} := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1, hterm⟩
        rcases (repSyndrome_eq_iff hd _ _).mp h0 with ⟨c1, hc1⟩
        rcases (repSyndrome_eq_iff hd _ _).mp h1 with ⟨c2, hc2⟩
        have hc12 : c1 = c2 := by
          have ht := congrFun hterm i₀
          rw [hc1 i₀, hc2 i₀] at ht
          simp only [supportVec, hi₀S1, hi₀S2, hi₀U, decide_false, decide_true] at ht
          cases c1 <;> cases c2 <;> simp at ht ⊢
        subst hc12
        cases c1
        · left; funext i t; fin_cases t <;> simp [compat, hc1, hc2]
        · right; funext i t; fin_cases t <;> simp [compat, hc1, hc2]
      · rintro (rfl | rfl)
        · refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨false, fun i => by simp [compat]⟩,
            (repSyndrome_eq_iff hd _ _).mpr ⟨false, fun i => by simp [compat]⟩,
            funext fun i => by simpa [compat] using hterm_xor i⟩
        · refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨true, fun i => by simp [compat]⟩,
            (repSyndrome_eq_iff hd _ _).mpr ⟨true, fun i => by simp [compat]⟩,
            funext fun i => by
              have hx := hterm_xor i
              simp only [compat, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
              rw [← hx]
              cases supportVec S₁ i <;> cases supportVec S₂ i <;> rfl⟩
    rw [hset, Finset.sum_pair hne_same, heval false false, heval true true]
    simp only [Finset.prod_const, hS1, hS2, hRcard, wordProb_two_abc p u hr1]
    simp [splitWRep]
    ring
  · have hset : Finset.univ.filter (fun Z : Fin d → Fin 2 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
        repSyndrome d (fun i => Z i 1) = repSyndrome d (supportVec S₂) ∧
        (fun i => xor (Z i 0) (Z i 1)) = supportVec R) =
        {compat false true, compat true false} := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1, hterm⟩
        rcases (repSyndrome_eq_iff hd _ _).mp h0 with ⟨c1, hc1⟩
        rcases (repSyndrome_eq_iff hd _ _).mp h1 with ⟨c2, hc2⟩
        have hc12 : c2 = !c1 := by
          have ht := congrFun hterm i₀
          rw [hc1 i₀, hc2 i₀] at ht
          simp only [supportVec, hi₀S1, hi₀S2, hi₀R, decide_false, decide_true] at ht
          cases c1 <;> cases c2 <;> simp at ht ⊢
        subst hc12
        cases c1
        · left; funext i t; fin_cases t <;> simp [compat, hc1, hc2]
        · right; funext i t; fin_cases t <;> simp [compat, hc1, hc2]
      · rintro (rfl | rfl)
        · refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨false, fun i => by simp [compat]⟩,
            (repSyndrome_eq_iff hd _ _).mpr ⟨true, fun i => by simp [compat]⟩,
            funext fun i => by
              have hx := hterm_xor i
              have hc := hterm_comp i
              simp only [compat, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
              rw [← hc, ← hx]
              cases supportVec S₁ i <;> cases supportVec S₂ i <;> rfl⟩
        · refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨true, fun i => by simp [compat]⟩,
            (repSyndrome_eq_iff hd _ _).mpr ⟨false, fun i => by simp [compat]⟩,
            funext fun i => by
              have hx := hterm_xor i
              have hc := hterm_comp i
              simp only [compat, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
              rw [← hc, ← hx]
              cases supportVec S₁ i <;> cases supportVec S₂ i <;> rfl⟩
    rw [hset, Finset.sum_pair hne_diff, heval false true, heval true false]
    simp only [Finset.prod_const, hS1, hS2, hRcard, wordProb_two_abc p u hr1]
    simp [splitWComp]
    ring

/-- Memoryless i.i.d. factorization on the split syndrome (SI Eq. (S11)):
`W_rep - W_comp = b^(m+1) (1 - 2p) [(1 - p)^(2m - 1) - p^(2m - 1)] > 0`. -/
theorem split_iid_dominance {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    splitWRep m (twoRoundA p p) (twoRoundB p p) (twoRoundC p p) -
      splitWComp m (twoRoundA p p) (twoRoundB p p) (twoRoundC p p) =
      (twoRoundB p p) ^ (m + 1) * (1 - 2 * p) * ((1 - p) ^ (2 * m - 1) - p ^ (2 * m - 1)) ∧
    splitWComp m (twoRoundA p p) (twoRoundB p p) (twoRoundC p p) <
      splitWRep m (twoRoundA p p) (twoRoundB p p) (twoRoundC p p) := by
  have hid : splitWRep m (twoRoundA p p) (twoRoundB p p) (twoRoundC p p) -
      splitWComp m (twoRoundA p p) (twoRoundB p p) (twoRoundC p p) =
      (twoRoundB p p) ^ (m + 1) * (1 - 2 * p) * ((1 - p) ^ (2 * m - 1) - p ^ (2 * m - 1)) := by
    unfold splitWRep splitWComp twoRoundA twoRoundB twoRoundC
    have h1 : 1 - 2 * p + p * p = (1 - p) ^ 2 := by ring
    have h2 : p * p = p ^ 2 := by ring
    rw [h1, h2]
    cases m with
    | zero => omega
    | succ k =>
      have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h2k]
      simp only [pow_succ, pow_mul, mul_pow]
      ring
  refine ⟨hid, ?_⟩
  have hb : 0 < (twoRoundB p p) ^ (m + 1) := pow_pos (mul_pos hp0 (by linarith)) _
  have h12p : 0 < 1 - 2 * p := by linarith
  have hpow : p ^ (2 * m - 1) < (1 - p) ^ (2 * m - 1) :=
    pow_lt_pow_left₀ (by linarith) (le_of_lt hp0) (by omega)
  have hpos : 0 < (twoRoundB p p) ^ (m + 1) * (1 - 2 * p) *
      ((1 - p) ^ (2 * m - 1) - p ^ (2 * m - 1)) :=
    mul_pos (mul_pos hb h12p) (sub_pos.mpr hpow)
  linarith

/-- Three-round separated syndrome `(H e_{S₁}, 0, H e_{S₂})` under `r₁ = 0, r₂ = v` (SI Section A.3):
summing over ALL three-round trajectories matching `(H e_{S₁}, 0, H e_{S₂})`, all four histories with
middle coset bit `c₂ = true` vanish identically by dead time, and the full logical-class sums for
terminal frames `e_{S₁ ∪ S₂}` and `e_R` equal the exact split weights with
`(a', b', c') = (1 - 3p + pv, p(1 - v), pv)`. -/
theorem split_syndrome_three_round_deadTime {m : ℕ} (hm : 1 ≤ m)
    (S₁ S₂ : Finset (Fin (2 * m + 1)))
    (hdisj : Disjoint S₁ S₂) (hS1 : S₁.card = m) (hS2 : S₂.card = 1)
    (p v : ℝ) {r : ℕ → ℝ} (hr1 : r 1 = 0) (hr2 : r 2 = v) :
    let d := 2 * m + 1
    let R : Finset (Fin d) := Finset.univ \ (S₁ ∪ S₂)
    let compat (c1 c2 c3 : Bool) : Fin d → Fin 3 → Bool :=
      fun i t => match t with
        | ⟨0, _⟩ => xor (supportVec S₁ i) c1
        | ⟨1, _⟩ => c2
        | ⟨2, _⟩ => xor (supportVec S₂ i) c3
    (∀ c1 c3 : Bool, multiWordProb p r (compat c1 true c3) = 0) ∧
    (∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 3 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
        repSyndrome d (fun i => Z i 1) = (fun _ => false) ∧
        repSyndrome d (fun i => Z i 2) = repSyndrome d (supportVec S₂) ∧
        (fun i => xor (xor (Z i 0) (Z i 1)) (Z i 2)) = supportVec (S₁ ∪ S₂)),
      multiWordProb p r Z) = splitWRep m (1 - 3 * p + p * v) (p * (1 - v)) (p * v) ∧
    (∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 3 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
        repSyndrome d (fun i => Z i 1) = (fun _ => false) ∧
        repSyndrome d (fun i => Z i 2) = repSyndrome d (supportVec S₂) ∧
        (fun i => xor (xor (Z i 0) (Z i 1)) (Z i 2)) = supportVec R),
      multiWordProb p r Z) = splitWComp m (1 - 3 * p + p * v) (p * (1 - v)) (p * v) := by
  dsimp only
  let d := 2 * m + 1
  have hd : 1 ≤ d := by omega
  let R : Finset (Fin d) := Finset.univ \ (S₁ ∪ S₂)
  have hS12 : (S₁ ∪ S₂).card = m + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hS1, hS2]
  have hRcard : R.card = m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S₁ ∪ S₂))
    have hu : (Finset.univ : Finset (Fin d)).card = 2 * m + 1 := by simp [d]
    dsimp only [R]; omega
  obtain ⟨i₀, hi₀S2⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hi₀S1 : i₀ ∉ S₁ := Finset.disjoint_right.mp hdisj hi₀S2
  have hi₀U : i₀ ∈ S₁ ∪ S₂ := Finset.mem_union_right _ hi₀S2
  have hi₀R : i₀ ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hi₀U
  let compat (c1 c2 c3 : Bool) : Fin d → Fin 3 → Bool :=
    fun i t => match t with
      | ⟨0, _⟩ => xor (supportVec S₁ i) c1
      | ⟨1, _⟩ => c2
      | ⟨2, _⟩ => xor (supportVec S₂ i) c3
  have hterm_xor : ∀ i : Fin d,
      xor (supportVec S₁ i) (supportVec S₂ i) = supportVec (S₁ ∪ S₂) i := by
    intro i
    by_cases h1 : i ∈ S₁
    · have h2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj h1
      simp [supportVec, h1, h2]
    · by_cases h2 : i ∈ S₂ <;> simp [supportVec, h1, h2]
  have hterm_comp : ∀ i : Fin d, (!(supportVec (S₁ ∪ S₂) i)) = supportVec R i := by
    intro i
    by_cases h : i ∈ S₁ ∪ S₂ <;> simp [supportVec, R, h]
  have hword3 : ∀ z : Fin 3 → Bool,
      wordProb p r z =
        match z 0, z 1, z 2 with
        | false, false, false => 1 - 3 * p + p * v
        | true,  false, true  => p * v
        | true,  false, false => p * (1 - v)
        | false, false, true  => p * (1 - v)
        | false, true,  false => p
        | true,  true,  false => 0
        | false, true,  true  => 0
        | true,  true,  true  => 0 := by
    intro z
    have h3 := wordProb_three p r z
    dsimp only at h3
    rw [h3, hr1, hr2]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> ring
  have hpart : ∀ (f : Fin d → ℝ),
      (∏ i : Fin d, f i) = (∏ i ∈ S₁, f i) * (∏ i ∈ S₂, f i) * (∏ i ∈ R, f i) := by
    intro f
    have hu : (Finset.univ : Finset (Fin d)) = (S₁ ∪ S₂) ∪ R := by ext i; simp [R]
    rw [hu, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union hdisj]
  have hvanish : ∀ c1 c3 : Bool, multiWordProb p r (compat c1 true c3) = 0 := by
    intro c1 c3
    unfold multiWordProb
    have hex : ∃ i : Fin d, xor (supportVec S₁ i) c1 = true := by
      cases c1
      · rcases Finset.card_pos.mp (by omega : 0 < S₁.card) with ⟨i, hi⟩
        exact ⟨i, by simp [supportVec, hi]⟩
      · rcases Finset.card_pos.mp (by omega : 0 < R.card) with ⟨i, hi⟩
        have hnot : i ∉ S₁ := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
        exact ⟨i, by simp [supportVec, hnot]⟩
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hword3]
    simp only [compat, hi]
    cases xor (supportVec S₂ i) c3 <;> rfl
  have heval : ∀ c1 c3 : Bool,
      multiWordProb p r (compat c1 false c3) =
        (∏ _i ∈ S₁, wordProb p r (fun t : Fin 3 => match t with | ⟨0, _⟩ => xor true c1 | ⟨1, _⟩ => false | ⟨2, _⟩ => xor false c3)) *
        (∏ _i ∈ S₂, wordProb p r (fun t : Fin 3 => match t with | ⟨0, _⟩ => xor false c1 | ⟨1, _⟩ => false | ⟨2, _⟩ => xor true c3)) *
        (∏ _i ∈ R, wordProb p r (fun t : Fin 3 => match t with | ⟨0, _⟩ => xor false c1 | ⟨1, _⟩ => false | ⟨2, _⟩ => xor false c3)) := by
    intro c1 c3
    unfold multiWordProb
    rw [hpart]
    have h1 : (∏ i ∈ S₁, wordProb p r (compat c1 false c3 i)) =
        ∏ _i ∈ S₁, wordProb p r (fun t : Fin 3 => match t with | ⟨0, _⟩ => xor true c1 | ⟨1, _⟩ => false | ⟨2, _⟩ => xor false c3) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi
      exact congrArg (wordProb p r) (funext fun t => by fin_cases t <;> simp [compat, supportVec, hi, hi2])
    have h2 : (∏ i ∈ S₂, wordProb p r (compat c1 false c3 i)) =
        ∏ _i ∈ S₂, wordProb p r (fun t : Fin 3 => match t with | ⟨0, _⟩ => xor false c1 | ⟨1, _⟩ => false | ⟨2, _⟩ => xor true c3) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
      exact congrArg (wordProb p r) (funext fun t => by fin_cases t <;> simp [compat, supportVec, hi, hi1])
    have h3 : (∏ i ∈ R, wordProb p r (compat c1 false c3 i)) =
        ∏ _i ∈ R, wordProb p r (fun t : Fin 3 => match t with | ⟨0, _⟩ => xor false c1 | ⟨1, _⟩ => false | ⟨2, _⟩ => xor false c3) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : i ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp hi).2
      have hi1 : i ∉ S₁ := fun h => hnot (Finset.mem_union_left _ h)
      have hi2 : i ∉ S₂ := fun h => hnot (Finset.mem_union_right _ h)
      exact congrArg (wordProb p r) (funext fun t => by fin_cases t <;> simp [compat, supportVec, hi1, hi2])
    rw [h1, h2, h3]
  have hcompat_syn : ∀ c1 c2 c3 : Bool,
      repSyndrome d (fun i => compat c1 c2 c3 i 0) = repSyndrome d (supportVec S₁) ∧
      repSyndrome d (fun i => compat c1 c2 c3 i 1) = (fun _ => false) ∧
      repSyndrome d (fun i => compat c1 c2 c3 i 2) = repSyndrome d (supportVec S₂) := by
    intro c1 c2 c3
    refine ⟨(repSyndrome_eq_iff hd _ _).mpr ⟨c1, fun i => rfl⟩,
      funext fun j => by simp [repSyndrome, compat],
      (repSyndrome_eq_iff hd _ _).mpr ⟨c3, fun i => rfl⟩⟩
  have hcompat_inj : ∀ a b : Bool × Bool × Bool,
      compat a.1 a.2.1 a.2.2 = compat b.1 b.2.1 b.2.2 → a = b := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
    have h0 := congrFun (congrFun h i₀) 0
    have h1 := congrFun (congrFun h i₀) 1
    have h2 := congrFun (congrFun h i₀) 2
    simp only [compat, supportVec, hi₀S1, hi₀S2, decide_false, decide_true,
      Bool.false_xor, Bool.true_xor] at h0 h1 h2
    have h3 : a3 = b3 := by cases a3 <;> cases b3 <;> simp_all
    subst h0; subst h1; subst h3; rfl
  have hsyn_zero_const : ∀ x : Fin d → Bool,
      repSyndrome d x = (fun _ => false) → ∃ c : Bool, ∀ i, x i = c := by
    intro x hx
    have h0 : repSyndrome d (fun _ => false) = (fun _ => false) := by
      funext j; simp [repSyndrome]
    rcases (repSyndrome_eq_iff hd x (fun _ => false)).mp (hx.trans h0.symm) with ⟨c, hc⟩
    exact ⟨c, fun i => by simpa using hc i⟩
  have hsum_coset : ∀ target : Bool,
      (∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 3 → Bool =>
          repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
          repSyndrome d (fun i => Z i 1) = (fun _ => false) ∧
          repSyndrome d (fun i => Z i 2) = repSyndrome d (supportVec S₂) ∧
          (fun i => xor (xor (Z i 0) (Z i 1)) (Z i 2)) =
            (if target then supportVec R else supportVec (S₁ ∪ S₂))),
        multiWordProb p r Z) =
      ∑ t : Bool × Bool × Bool,
        if xor (xor t.1 t.2.1) t.2.2 = target then multiWordProb p r (compat t.1 t.2.1 t.2.2) else 0 := by
    intro target
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun t _ => compat t.1 t.2.1 t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨c1, c2, c3⟩ ht
      have hpar : xor (xor c1 c2) c3 = target := (Finset.mem_filter.mp ht).2
      have hsyn := hcompat_syn c1 c2 c3
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hsyn.1, hsyn.2.1, hsyn.2.2, ?_⟩
      funext i
      have hx := hterm_xor i
      have hc := hterm_comp i
      have hbool : ∀ a b x1 x2 x3 : Bool,
          xor (xor (xor a x1) x2) (xor b x3) = xor (xor a b) (xor (xor x1 x2) x3) := by decide
      simp only [compat]
      rw [hbool, hx, hpar]
      cases target
      · simp
      · simp [← hc]
    · intro a _ b _ heq
      exact hcompat_inj a b heq
    · intro Z hZ
      rcases (Finset.mem_filter.mp hZ).2 with ⟨h0, h1, h2, hterm⟩
      rcases (repSyndrome_eq_iff hd _ _).mp h0 with ⟨c1, hc1⟩
      rcases hsyn_zero_const _ h1 with ⟨c2, hc2⟩
      rcases (repSyndrome_eq_iff hd _ _).mp h2 with ⟨c3, hc3⟩
      have hZeq : Z = compat c1 c2 c3 := by
        funext i t; fin_cases t
        · exact hc1 i
        · exact hc2 i
        · exact hc3 i
      refine ⟨(c1, c2, c3), ?_, hZeq.symm⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have ht := congrFun hterm i₀
      rw [hc1 i₀, hc2 i₀, hc3 i₀] at ht
      cases target
      · simp only [Bool.false_eq_true, ↓reduceIte, supportVec, hi₀S1, hi₀S2, hi₀U,
          decide_false, decide_true] at ht
        cases c1 <;> cases c2 <;> cases c3 <;> simp at ht ⊢
      · simp only [↓reduceIte, supportVec, hi₀S1, hi₀S2, hi₀R,
          decide_false, decide_true] at ht
        cases c1 <;> cases c2 <;> cases c3 <;> simp at ht ⊢
  refine ⟨hvanish, ?_, ?_⟩
  · have h := hsum_coset false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hvanish]
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
    rw [heval false false, heval true true]
    simp only [Finset.prod_const, hS1, hS2, hRcard, hword3]
    simp [splitWRep]
    ring
  · have h := hsum_coset true
    simp only [↓reduceIte] at h
    rw [h]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hvanish]
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    rw [heval false true, heval true false]
    simp only [Finset.prod_const, hS1, hS2, hRcard, hword3]
    simp [splitWComp]
    ring

/-! ### 4. Split-syndrome burst thresholds `u_burst(p; 2m+1)` and `v_burst(p; 2m+1)` -/

/-- Unified no-fault single-site word probability `a_k(p, u) = 1 - k p + p u`:
`k = 2` is the two-round parameter `twoRoundA p u = 1 - 2p + pu`;
`k = 3` is the three-round dead-time parameter `a' = 1 - 3p + pv`. -/
def splitA (k : ℕ) (p u : ℝ) : ℝ := 1 - (k : ℝ) * p + p * u

private noncomputable def splitMarginScaled (k m : ℕ) (p u : ℝ) : ℝ :=
  (splitA k p u * (p * u) ^ m + (splitA k p u) ^ m * (p * u)) /
    ((splitA k p u) ^ m + (p * u) ^ m) - p * (1 - u)

private lemma split_diff_eq_scaled {k m : ℕ} {p u : ℝ} (ha : 0 < splitA k p u) (hu0 : 0 ≤ u)
    (hp0 : 0 < p) :
    splitWComp m (splitA k p u) (p * (1 - u)) (p * u) -
      splitWRep m (splitA k p u) (p * (1 - u)) (p * u) =
      (p * (1 - u)) ^ m * ((splitA k p u) ^ m + (p * u) ^ m) * splitMarginScaled k m p u := by
  have hden : 0 < (splitA k p u) ^ m + (p * u) ^ m := by positivity
  unfold splitWComp splitWRep splitMarginScaled
  field_simp [ne_of_gt hden]
  ring

private lemma splitMarginScaled_strictMono {k m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hpk : p < 1 / (k : ℝ)) (hk : 1 ≤ k) :
    StrictMonoOn (splitMarginScaled k m p) (Set.Icc 0 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1kp : 0 < 1 - (k : ℝ) * p := by
    have := (lt_div_iff₀ hkpos).mp hpk
    linarith
  have hform : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      splitMarginScaled k m p u =
        splitA k p u * (1 - (1 - (p * u) / splitA k p u) / (1 + ((p * u) / splitA k p u) ^ m)) -
          p * (1 - u) := by
    intro u hu
    have ha : 0 < splitA k p u := by unfold splitA; nlinarith [hu.1]
    have hpu : 0 ≤ p * u := mul_nonneg (le_of_lt hp0) hu.1
    have hden1 : 0 < (splitA k p u) ^ m + (p * u) ^ m := by positivity
    have hden2 : 0 < 1 + ((p * u) / splitA k p u) ^ m := by positivity
    unfold splitMarginScaled
    rw [div_pow]
    field_simp [ne_of_gt ha, ne_of_gt hden1, ne_of_gt hden2]
    ring
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [hform u₁ hu₁, hform u₂ hu₂]
  have ha1 : 0 < splitA k p u₁ := by unfold splitA; nlinarith [hu₁.1]
  have ha2 : 0 < splitA k p u₂ := by unfold splitA; nlinarith [hu₂.1]
  have ha_lt : splitA k p u₁ < splitA k p u₂ := by unfold splitA; nlinarith
  let x1 := p * u₁ / splitA k p u₁
  let x2 := p * u₂ / splitA k p u₂
  have hx1_nn : 0 ≤ x1 := div_nonneg (mul_nonneg (le_of_lt hp0) hu₁.1) (le_of_lt ha1)
  have hx2_lt1 : x2 < 1 := by
    dsimp only [x2]
    rw [div_lt_one ha2]
    unfold splitA; linarith
  have hx_lt : x1 < x2 := by
    dsimp only [x1, x2]
    rw [div_lt_div_iff₀ ha1 ha2]
    have hdiff : p * u₂ * splitA k p u₁ - p * u₁ * splitA k p u₂ =
        p * (1 - (k : ℝ) * p) * (u₂ - u₁) := by unfold splitA; ring
    have hpos : 0 < p * (1 - (k : ℝ) * p) * (u₂ - u₁) :=
      mul_pos (mul_pos hp0 h1kp) (sub_pos.mpr hlt)
    linarith
  have hx2_nn : 0 ≤ x2 := le_trans hx1_nn (le_of_lt hx_lt)
  have h1mx_lt : 1 - x2 < 1 - x1 := by linarith
  have h1mx2_pos : 0 < 1 - x2 := by linarith
  have hden_lt : 1 + x1 ^ m < 1 + x2 ^ m := by
    have := pow_lt_pow_left₀ hx_lt hx1_nn (by omega : m ≠ 0)
    linarith
  have hden1_pos : 0 < 1 + x1 ^ m := by
    have : 0 ≤ x1 ^ m := pow_nonneg hx1_nn m; linarith
  have hden2_pos : 0 < 1 + x2 ^ m := by
    have : 0 ≤ x2 ^ m := pow_nonneg hx2_nn m; linarith
  have hfrac_lt : (1 - x2) / (1 + x2 ^ m) < (1 - x1) / (1 + x1 ^ m) := by
    calc (1 - x2) / (1 + x2 ^ m)
        < (1 - x1) / (1 + x2 ^ m) := div_lt_div_of_pos_right h1mx_lt hden2_pos
      _ < (1 - x1) / (1 + x1 ^ m) := div_lt_div_of_pos_left (by linarith) hden1_pos hden_lt
  have hg1_nn : 0 ≤ 1 - (1 - x1) / (1 + x1 ^ m) := by
    have hle : (1 - x1) / (1 + x1 ^ m) ≤ 1 := by
      rw [div_le_one hden1_pos]
      have : 0 ≤ x1 ^ m := pow_nonneg hx1_nn m
      linarith
    linarith
  have hmul_lt : splitA k p u₁ * (1 - (1 - x1) / (1 + x1 ^ m)) <
      splitA k p u₂ * (1 - (1 - x2) / (1 + x2 ^ m)) := by
    calc splitA k p u₁ * (1 - (1 - x1) / (1 + x1 ^ m))
        ≤ splitA k p u₂ * (1 - (1 - x1) / (1 + x1 ^ m)) :=
          mul_le_mul_of_nonneg_right (le_of_lt ha_lt) hg1_nn
      _ < splitA k p u₂ * (1 - (1 - x2) / (1 + x2 ^ m)) :=
          mul_lt_mul_of_pos_left (by linarith) ha2
  have hb_lt : p * (1 - u₂) < p * (1 - u₁) := by nlinarith
  linarith

/-- **Existence & Uniqueness of the split-syndrome burst reversal threshold** (SI Section A.3):
for both `k = 2` (two-round split syndrome, `u_burst(p; 2m + 1)`) and `k = 3` (three-round
dead-time separated syndrome, `v_burst(p; 2m + 1)`), whenever `m ≥ 1` and `0 < p < 1 / k`, there
exists a unique crossing `u_* ∈ (0, 1)` where `W_comp = W_rep`. -/
theorem existsUnique_split_burst_threshold {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hpk : p < 1 / (k : ℝ)) :
    ∃! uStar : ℝ, uStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      splitWComp m (splitA k p uStar) (p * (1 - uStar)) (p * uStar) =
        splitWRep m (splitA k p uStar) (p * (1 - uStar)) (p * uStar) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1kp : 0 < 1 - (k : ℝ) * p := by
    have := (lt_div_iff₀ hkpos).mp hpk
    linarith
  have hcont : ContinuousOn (splitMarginScaled k m p) (Set.Icc 0 1) := by
    unfold splitMarginScaled splitA
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro u hu
    have ha : 0 < 1 - (k : ℝ) * p + p * u := by nlinarith [hu.1]
    have hpu : 0 ≤ p * u := mul_nonneg (le_of_lt hp0) hu.1
    exact ne_of_gt (by positivity)
  have hmono := splitMarginScaled_strictMono (k := k) hm hp0 hpk (by omega)
  have h0 : splitMarginScaled k m p 0 < 0 := by
    unfold splitMarginScaled splitA
    have ha0 : 0 < 1 - (k : ℝ) * p + p * 0 := by linarith
    rw [mul_zero, zero_pow (by omega : m ≠ 0)]
    simp only [mul_zero, add_zero, zero_div, sub_zero, mul_one]
    linarith
  have h1 : 0 < splitMarginScaled k m p 1 := by
    unfold splitMarginScaled splitA
    have ha1 : 0 < 1 - (k : ℝ) * p + p * 1 := by linarith
    simp only [mul_one, sub_self, mul_zero, sub_zero]
    positivity
  have hmem : (0 : ℝ) ∈ Set.Icc (splitMarginScaled k m p 0) (splitMarginScaled k m p 1) :=
    ⟨le_of_lt h0, le_of_lt h1⟩
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨uStar, huIcc, hzu⟩
  have hu0 : 0 < uStar := lt_of_le_of_ne huIcc.1 (by rintro rfl; linarith)
  have hu1 : uStar < 1 := lt_of_le_of_ne huIcc.2 (by rintro rfl; linarith)
  have haStar : 0 < splitA k p uStar := by unfold splitA; nlinarith
  have heqStar : splitWComp m (splitA k p uStar) (p * (1 - uStar)) (p * uStar) =
      splitWRep m (splitA k p uStar) (p * (1 - uStar)) (p * uStar) := by
    have hd := split_diff_eq_scaled (k := k) (m := m) haStar (le_of_lt hu0) hp0
    rw [hzu, mul_zero] at hd
    linarith
  refine ⟨uStar, ⟨⟨hu0, hu1⟩, heqStar⟩, ?_⟩
  intro u' ⟨hu'Ioo, hu'eq⟩
  have ha' : 0 < splitA k p u' := by unfold splitA; nlinarith [hu'Ioo.1]
  have hd' := split_diff_eq_scaled (k := k) (m := m) ha' (le_of_lt hu'Ioo.1) hp0
  have hb' : 0 < (p * (1 - u')) ^ m := pow_pos (mul_pos hp0 (sub_pos.mpr hu'Ioo.2)) m
  have hden' : 0 < (splitA k p u') ^ m + (p * u') ^ m := by
    have : 0 ≤ p * u' := mul_nonneg (le_of_lt hp0) (le_of_lt hu'Ioo.1)
    positivity
  have hzu' : splitMarginScaled k m p u' = 0 := by
    have hprod : (p * (1 - u')) ^ m * ((splitA k p u') ^ m + (p * u') ^ m) *
        splitMarginScaled k m p u' = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hleft | hright
    · exact absurd hleft (ne_of_gt (mul_pos hb' hden'))
    · exact hright
  have hu'Icc : u' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu'Ioo.1, le_of_lt hu'Ioo.2⟩
  rcases lt_trichotomy u' uStar with hlt | rfl | hgt
  · linarith [hmono hu'Icc huIcc hlt]
  · rfl
  · linarith [hmono huIcc hu'Icc hgt]

/-- Sign regime accompanying `existsUnique_split_burst_threshold`:
`W_rep > W_comp` on `[0, u_*)` and `W_comp > W_rep` on `(u_*, 1)` (positive-probability records). -/
theorem split_burst_sign_regime {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {p uStar : ℝ}
    (hp0 : 0 < p) (hpk : p < 1 / (k : ℝ)) (huStar : uStar ∈ Set.Ioo (0 : ℝ) 1)
    (heq : splitWComp m (splitA k p uStar) (p * (1 - uStar)) (p * uStar) =
      splitWRep m (splitA k p uStar) (p * (1 - uStar)) (p * uStar)) :
    (∀ u ∈ Set.Ico (0 : ℝ) uStar,
      splitWComp m (splitA k p u) (p * (1 - u)) (p * u) <
        splitWRep m (splitA k p u) (p * (1 - u)) (p * u)) ∧
    (∀ u ∈ Set.Ioo uStar 1,
      splitWRep m (splitA k p u) (p * (1 - u)) (p * u) <
        splitWComp m (splitA k p u) (p * (1 - u)) (p * u)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1kp : 0 < 1 - (k : ℝ) * p := by
    have := (lt_div_iff₀ hkpos).mp hpk
    linarith
  have hmono := splitMarginScaled_strictMono (k := k) hm hp0 hpk (by omega)
  have haStar : 0 < splitA k p uStar := by unfold splitA; nlinarith [huStar.1]
  have hzu : splitMarginScaled k m p uStar = 0 := by
    have hd := split_diff_eq_scaled (k := k) (m := m) haStar (le_of_lt huStar.1) hp0
    have hb : 0 < (p * (1 - uStar)) ^ m := pow_pos (mul_pos hp0 (sub_pos.mpr huStar.2)) m
    have hden : 0 < (splitA k p uStar) ^ m + (p * uStar) ^ m := by
      have : 0 ≤ p * uStar := mul_nonneg (le_of_lt hp0) (le_of_lt huStar.1)
      positivity
    have hprod : (p * (1 - uStar)) ^ m * ((splitA k p uStar) ^ m + (p * uStar) ^ m) *
        splitMarginScaled k m p uStar = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (mul_pos hb hden))
  have huIcc : uStar ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt huStar.1, le_of_lt huStar.2⟩
  constructor
  · intro u hu
    have hu1 : u < 1 := lt_trans hu.2 huStar.2
    have ha : 0 < splitA k p u := by unfold splitA; nlinarith [hu.1]
    have hd := split_diff_eq_scaled (k := k) (m := m) ha hu.1 hp0
    have hsc : splitMarginScaled k m p u < 0 := by
      rw [← hzu]; exact hmono ⟨hu.1, le_of_lt hu1⟩ huIcc hu.2
    have hfac : 0 < (p * (1 - u)) ^ m * ((splitA k p u) ^ m + (p * u) ^ m) := by
      have hpu : 0 ≤ p * u := mul_nonneg (le_of_lt hp0) hu.1
      have hb : 0 < p * (1 - u) := mul_pos hp0 (sub_pos.mpr hu1)
      positivity
    nlinarith [mul_neg_of_pos_of_neg hfac hsc]
  · intro u hu
    have hu0 : 0 < u := lt_trans huStar.1 hu.1
    have ha : 0 < splitA k p u := by unfold splitA; nlinarith
    have hd := split_diff_eq_scaled (k := k) (m := m) ha (le_of_lt hu0) hp0
    have hsc : 0 < splitMarginScaled k m p u := by
      rw [← hzu]; exact hmono huIcc ⟨le_of_lt hu0, le_of_lt hu.2⟩ hu.1
    have hfac : 0 < (p * (1 - u)) ^ m * ((splitA k p u) ^ m + (p * u) ^ m) := by
      have hpu : 0 ≤ p * u := mul_nonneg (le_of_lt hp0) (le_of_lt hu0)
      have hb : 0 < p * (1 - u) := mul_pos hp0 (sub_pos.mpr hu.2)
      positivity
    nlinarith [mul_pos hfac hsc]

/-- Canonical split-syndrome burst threshold:
`splitBurstThreshold 2 m p = u_burst(p; 2m + 1)` (two-round split syndrome) and
`splitBurstThreshold 3 m p = v_burst(p; 2m + 1)` (three-round dead-time separated syndrome). -/
noncomputable def splitBurstThreshold (k m : ℕ) (p : ℝ) : ℝ :=
  if h : 2 ≤ k ∧ 1 ≤ m ∧ 0 < p ∧ p < 1 / (k : ℝ) then
    (existsUnique_split_burst_threshold h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

lemma splitBurstThreshold_spec {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hpk : p < 1 / (k : ℝ)) :
    splitBurstThreshold k m p ∈ Set.Ioo (0 : ℝ) 1 ∧
      splitWComp m (splitA k p (splitBurstThreshold k m p))
        (p * (1 - splitBurstThreshold k m p)) (p * splitBurstThreshold k m p) =
      splitWRep m (splitA k p (splitBurstThreshold k m p))
        (p * (1 - splitBurstThreshold k m p)) (p * splitBurstThreshold k m p) := by
  unfold splitBurstThreshold
  rw [dif_pos ⟨hk, hm, hp0, hpk⟩]
  exact (existsUnique_split_burst_threshold hk hm hp0 hpk).choose_spec.1

/-- For the two-round split syndrome (`k = 2`), the burst threshold satisfies
`p < u_burst(p; 2m + 1) < 1` because memoryless i.i.d. (`u = p`) strictly favors `W_rep`. -/
theorem splitBurstThreshold_two_gt_p {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    p < splitBurstThreshold 2 m p ∧ splitBurstThreshold 2 m p < 1 := by
  have hpk : p < 1 / ((2 : ℕ) : ℝ) := by norm_num; exact hp1
  have hspec := splitBurstThreshold_spec (k := 2) (m := m) le_rfl hm hp0 hpk
  have hreg := split_burst_sign_regime (k := 2) (m := m) le_rfl hm hp0 hpk hspec.1 hspec.2
  have hiid := (split_iid_dominance hm hp0 hp1).2
  have ha2 : splitA 2 p p = twoRoundA p p := by unfold splitA twoRoundA; norm_num
  have hlt : splitWComp m (splitA 2 p p) (p * (1 - p)) (p * p) <
      splitWRep m (splitA 2 p p) (p * (1 - p)) (p * p) := by
    rw [ha2]; exact hiid
  refine ⟨?_, hspec.1.2⟩
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [heq] at hspec; linarith
  · have := hreg.2 p ⟨hgt, by linarith⟩
    linarith

/-- Leading-order scaled weight difference for general `k ≥ 2` (`k = 2` two-round and `k = 3`
three-round dead-time):
for `m = 1` (`d = 3`), `(W_comp - W_rep) / p² → (1 - u)(3u - 1)`;
for `m ≥ 2` (odd `d ≥ 5`), `(W_comp - W_rep) / p^(m+1) → (1 - u)^m (2u - 1)`. -/
theorem split_syndrome_limiting_thresholds_general (k : ℕ) :
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun p => (splitWComp 1 (splitA k p u) (p * (1 - u)) (p * u) -
          splitWRep 1 (splitA k p u) (p * (1 - u)) (p * u)) / p ^ 2)
        (𝓝[>] 0) (𝓝 ((1 - u) * (3 * u - 1)))) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun p => (splitWComp m (splitA k p u) (p * (1 - u)) (p * u) -
          splitWRep m (splitA k p u) (p * (1 - u)) (p * u)) / p ^ (m + 1))
        (𝓝[>] 0) (𝓝 ((1 - u) ^ m * (2 * u - 1)))) := by
  constructor
  · intro u _
    have hcont : Continuous (fun p : ℝ =>
        (1 - u) * (2 * (1 - (k : ℝ) * p + p * u) * u -
          (1 - u) * (1 - (k : ℝ) * p + 2 * p * u))) := by
      fun_prop
    have hlim : Tendsto (fun p : ℝ =>
        (1 - u) * (2 * (1 - (k : ℝ) * p + p * u) * u -
          (1 - u) * (1 - (k : ℝ) * p + 2 * p * u)))
        (𝓝[>] 0) (𝓝 ((1 - u) * (3 * u - 1))) := by
      have h0 := hcont.tendsto 0
      have hev : (1 - u) * (2 * (1 - (k : ℝ) * (0 : ℝ) + 0 * u) * u -
          (1 - u) * (1 - (k : ℝ) * 0 + 2 * 0 * u)) = (1 - u) * (3 * u - 1) := by ring
      rw [hev] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hpne : p ≠ 0 := ne_of_gt hp
    unfold splitWComp splitWRep splitA
    field_simp [hpne]
    ring
  · intro m hm u _
    have hcont : Continuous (fun p : ℝ =>
        (1 - u) ^ m * ((1 - (k : ℝ) * p + p * u) * p ^ (m - 1) * u ^ m +
          (1 - (k : ℝ) * p + p * u) ^ m * u -
          (1 - u) * ((1 - (k : ℝ) * p + p * u) ^ m + p ^ m * u ^ m))) := by
      fun_prop
    have hlim : Tendsto (fun p : ℝ =>
        (1 - u) ^ m * ((1 - (k : ℝ) * p + p * u) * p ^ (m - 1) * u ^ m +
          (1 - (k : ℝ) * p + p * u) ^ m * u -
          (1 - u) * ((1 - (k : ℝ) * p + p * u) ^ m + p ^ m * u ^ m)))
        (𝓝[>] 0) (𝓝 ((1 - u) ^ m * (2 * u - 1))) := by
      have h0 := hcont.tendsto 0
      have hm1 : m - 1 ≠ 0 := by omega
      have hm0 : m ≠ 0 := by omega
      have hev : (1 - u) ^ m * ((1 - (k : ℝ) * (0 : ℝ) + 0 * u) * (0 : ℝ) ^ (m - 1) * u ^ m +
          (1 - (k : ℝ) * (0 : ℝ) + 0 * u) ^ m * u -
          (1 - u) * ((1 - (k : ℝ) * (0 : ℝ) + 0 * u) ^ m + (0 : ℝ) ^ m * u ^ m)) =
          (1 - u) ^ m * (2 * u - 1) := by
        rw [zero_pow hm1, zero_pow hm0]; ring
      rw [hev] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hpne : p ≠ 0 := ne_of_gt hp
    unfold splitWComp splitWRep splitA
    cases m with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
      field_simp [hpne]

/-- Two-round specialization of `split_syndrome_limiting_thresholds_general` (SI Section A.3). -/
theorem split_syndrome_limiting_thresholds :
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun p => (splitWComp 1 (twoRoundA p u) (twoRoundB p u) (twoRoundC p u) -
          splitWRep 1 (twoRoundA p u) (twoRoundB p u) (twoRoundC p u)) / p ^ 2)
        (𝓝[>] 0) (𝓝 ((1 - u) * (3 * u - 1)))) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun p => (splitWComp m (twoRoundA p u) (twoRoundB p u) (twoRoundC p u) -
          splitWRep m (twoRoundA p u) (twoRoundB p u) (twoRoundC p u)) / p ^ (m + 1))
        (𝓝[>] 0) (𝓝 ((1 - u) ^ m * (2 * u - 1)))) := by
  have h := split_syndrome_limiting_thresholds_general 2
  have ha : ∀ p u : ℝ, splitA 2 p u = twoRoundA p u := fun p u => by
    unfold splitA twoRoundA; norm_num
  simpa only [ha, twoRoundB, twoRoundC] using h

/-- **Exact small-`p` convergence of `u_burst(p; 2m + 1)` and `v_burst(p; 2m + 1)`** (SI Section A.3):
for both `k = 2` (two-round split syndrome) and `k = 3` (three-round dead-time separated syndrome),
the unique burst threshold converges as `p → 0⁺` to `1/3` for `m = 1` (`d = 3`) and to `1/2` for
`m ≥ 2` (odd `d ≥ 5`). -/
theorem splitBurstThreshold_tendsto {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    Tendsto (splitBurstThreshold k m) (𝓝[>] 0) (𝓝 (if m = 1 then (1 / 3 : ℝ) else 1 / 2)) := by
  let vStar : ℝ := if m = 1 then (1 / 3 : ℝ) else 1 / 2
  have hvStar_pos : 0 < vStar := by dsimp only [vStar]; split_ifs <;> norm_num
  have hvStar_lt1 : vStar < 1 := by dsimp only [vStar]; split_ifs <;> norm_num
  rw [Metric.tendsto_nhds]
  intro ε hε
  let uLo : ℝ := max (vStar / 2) (vStar - ε / 2)
  let uHi : ℝ := min ((1 + vStar) / 2) (vStar + ε / 2)
  have huLo_Ioo : uLo ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      lt_trans (max_lt (by linarith) (by linarith)) hvStar_lt1⟩
  have huHi_Ioo : uHi ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans hvStar_pos (lt_min (by linarith) (by linarith)),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have huLo_lt : uLo < vStar := max_lt (by linarith) (by linarith)
  have huHi_gt : vStar < uHi := lt_min (by linarith) (by linarith)
  have huLo_close : vStar - ε < uLo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have huHi_close : uHi < vStar + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hgen := split_syndrome_limiting_thresholds_general k
  have hsign : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (u < vStar → ∀ᶠ p in 𝓝[>] 0,
        splitWComp m (splitA k p u) (p * (1 - u)) (p * u) <
          splitWRep m (splitA k p u) (p * (1 - u)) (p * u)) ∧
      (vStar < u → ∀ᶠ p in 𝓝[>] 0,
        splitWRep m (splitA k p u) (p * (1 - u)) (p * u) <
          splitWComp m (splitA k p u) (p * (1 - u)) (p * u)) := by
    intro u hu
    by_cases hm1 : m = 1
    · subst hm1
      have hv_eq : vStar = 1 / 3 := by simp [vStar]
      have hlim := hgen.1 u hu
      constructor
      · intro hlt
        have hneg : (1 - u) * (3 * u - 1) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) (by linarith)
        filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hneg)] with p hp hq
        have hp2 : 0 < p ^ 2 := pow_pos hp 2
        have hsub : splitWComp 1 (splitA k p u) (p * (1 - u)) (p * u) -
            splitWRep 1 (splitA k p u) (p * (1 - u)) (p * u) < 0 :=
          (div_neg_iff.mp hq).elim (fun h => absurd hp2 (not_lt_of_ge (le_of_lt h.2))) (fun h => h.1)
        linarith
      · intro hgt
        have hpos : 0 < (1 - u) * (3 * u - 1) :=
          mul_pos (sub_pos.mpr hu.2) (by linarith)
        filter_upwards [self_mem_nhdsWithin, hlim.eventually (lt_mem_nhds hpos)] with p hp hq
        have hp2 : 0 < p ^ 2 := pow_pos hp 2
        have hsub : 0 < splitWComp 1 (splitA k p u) (p * (1 - u)) (p * u) -
            splitWRep 1 (splitA k p u) (p * (1 - u)) (p * u) :=
          (div_pos_iff.mp hq).elim (fun h => h.1) (fun h => absurd hp2 (not_lt_of_ge (le_of_lt h.2)))
        linarith
    · have hm2 : 2 ≤ m := by omega
      have hv_eq : vStar = 1 / 2 := by simp [vStar, hm1]
      have hlim := hgen.2 m hm2 u hu
      constructor
      · intro hlt
        have hneg : (1 - u) ^ m * (2 * u - 1) < 0 :=
          mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hu.2) m) (by linarith)
        filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hneg)] with p hp hq
        have hpm : 0 < p ^ (m + 1) := pow_pos hp (m + 1)
        have hsub : splitWComp m (splitA k p u) (p * (1 - u)) (p * u) -
            splitWRep m (splitA k p u) (p * (1 - u)) (p * u) < 0 :=
          (div_neg_iff.mp hq).elim (fun h => absurd hpm (not_lt_of_ge (le_of_lt h.2))) (fun h => h.1)
        linarith
      · intro hgt
        have hpos : 0 < (1 - u) ^ m * (2 * u - 1) :=
          mul_pos (pow_pos (sub_pos.mpr hu.2) m) (by linarith)
        filter_upwards [self_mem_nhdsWithin, hlim.eventually (lt_mem_nhds hpos)] with p hp hq
        have hpm : 0 < p ^ (m + 1) := pow_pos hp (m + 1)
        have hsub : 0 < splitWComp m (splitA k p u) (p * (1 - u)) (p * u) -
            splitWRep m (splitA k p u) (p * (1 - u)) (p * u) :=
          (div_pos_iff.mp hq).elim (fun h => h.1) (fun h => absurd hpm (not_lt_of_ge (le_of_lt h.2)))
        linarith
  have hsmall : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1 / (k : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (k : ℝ)))
  filter_upwards [self_mem_nhdsWithin, hsmall, (hsign uLo huLo_Ioo).1 huLo_lt,
    (hsign uHi huHi_Ioo).2 huHi_gt] with p hp0 hpk hlo hhi
  have hspec := splitBurstThreshold_spec hk hm hp0 hpk
  have hreg := split_burst_sign_regime hk hm hp0 hpk hspec.1 hspec.2
  have h1 : uLo < splitBurstThreshold k m p := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hspec; linarith
    · have := hreg.2 uLo ⟨hgt, huLo_Ioo.2⟩
      linarith
  have h2 : splitBurstThreshold k m p < uHi := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hspec; linarith
    · have := hreg.1 uHi ⟨le_of_lt huHi_Ioo.1, hlt⟩
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Three-round separated-syndrome reversal on genuine `deadTimeWaitingLaw`s** (SI Section A.3):
for `m ≥ 1`, `0 < p < 1/3`, and `v ∈ [0, 1)`, instantiates `deadTimeWaitingLaw (K := 2)` with
`rate = p`, `r_1 = 0`, `r_2 = v` and certifies that the exact three-round separated-syndrome
coset weights reverse across `v_burst(p; 2m + 1) = splitBurstThreshold 3 m p`. -/
theorem split_syndrome_three_round_waitingTimeLaw {m : ℕ} (hm : 1 ≤ m)
    (S₁ S₂ : Finset (Fin (2 * m + 1)))
    (hdisj : Disjoint S₁ S₂) (hS1 : S₁.card = m) (hS2 : S₂.card = 1)
    {p v : ℝ} (hp0 : 0 < p) (hp3 : p < 1 / 3) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    let L := deadTimeWaitingLaw (K := 2) le_rfl hp0 (by norm_num; exact hp3) hv0 hv1
    let d := 2 * m + 1
    let R : Finset (Fin d) := Finset.univ \ (S₁ ∪ S₂)
    let Wrep : ℝ := ∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 3 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
        repSyndrome d (fun i => Z i 1) = (fun _ => false) ∧
        repSyndrome d (fun i => Z i 2) = repSyndrome d (supportVec S₂) ∧
        (fun i => xor (xor (Z i 0) (Z i 1)) (Z i 2)) = supportVec (S₁ ∪ S₂)),
      multiWordProb L.rate (returnProb L.pmf) Z
    let Wcomp : ℝ := ∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 3 → Bool =>
        repSyndrome d (fun i => Z i 0) = repSyndrome d (supportVec S₁) ∧
        repSyndrome d (fun i => Z i 1) = (fun _ => false) ∧
        repSyndrome d (fun i => Z i 2) = repSyndrome d (supportVec S₂) ∧
        (fun i => xor (xor (Z i 0) (Z i 1)) (Z i 2)) = supportVec R),
      multiWordProb L.rate (returnProb L.pmf) Z
    L.rate = p ∧ returnProb L.pmf 1 = 0 ∧ returnProb L.pmf 2 = v ∧
    (v < splitBurstThreshold 3 m p → Wcomp < Wrep) ∧
    (splitBurstThreshold 3 m p < v → Wrep < Wcomp) := by
  dsimp only
  have hpK : p < 1 / (((2 : ℕ) : ℝ) + 1) := by norm_num; exact hp3
  have hrate := deadTimeWaitingLaw_rate (K := 2) le_rfl hp0 hpK hv0 hv1
  have hret := deadTimeWaitingLaw_returnProb (K := 2) le_rfl hp0 hpK hv0 hv1
  have hr1 : returnProb (deadTimeWaitingLaw (K := 2) le_rfl hp0 hpK hv0 hv1).pmf 1 = 0 :=
    hret.1 1 le_rfl (by omega)
  have hr2 : returnProb (deadTimeWaitingLaw (K := 2) le_rfl hp0 hpK hv0 hv1).pmf 2 = v := hret.2
  have hw := split_syndrome_three_round_deadTime hm S₁ S₂ hdisj hS1 hS2 p v hr1 hr2
  have hp3k : p < 1 / ((3 : ℕ) : ℝ) := by norm_num; exact hp3
  have hspec := splitBurstThreshold_spec (k := 3) (m := m) (by omega) hm hp0 hp3k
  have hreg := split_burst_sign_regime (k := 3) (m := m) (by omega) hm hp0 hp3k hspec.1 hspec.2
  have ha3 : ∀ x : ℝ, splitA 3 p x = 1 - 3 * p + p * x := fun x => by unfold splitA; norm_num
  refine ⟨hrate, hr1, hr2, ?_, ?_⟩
  · intro hlt
    rw [hrate, hw.2.1, hw.2.2, ← ha3 v]
    exact hreg.1 v ⟨hv0, hlt⟩
  · intro hgt
    rw [hrate, hw.2.1, hw.2.2, ← ha3 v]
    exact hreg.2 v ⟨hgt, hv1⟩

/-! ### 5. Microscopic verification of Supplementary Table S1 (`tab:two_round_classes`) -/

/-- Zero two-bit syndrome increment `00` for the three-qubit repetition code. -/
def zeroSyn2 : Fin 2 → Bool := fun _ => false

/-- Classification of the 16 two-round three-qubit syndrome records `y : Fin 2 → Fin 2 → Bool`
into the four symmetry classes of Supplementary Table S1:
* `0`: `(00, 00)` (multiplicity `1`)
* `1`: `(00, H e_i)` or `(H e_i, 00)` (multiplicity `6`)
* `2`: `(H e_i, H e_i)` with `H e_i ≠ 00` (multiplicity `3`)
* `3`: `(H e_i, H e_j)` with distinct nonzero `H e_i ≠ H e_j` (multiplicity `6`). -/
def rep3TwoRoundClass (y : Fin 2 → Fin 2 → Bool) : Fin 4 :=
  if y 0 = zeroSyn2 ∧ y 1 = zeroSyn2 then 0
  else if y 0 = zeroSyn2 ∨ y 1 = zeroSyn2 then 1
  else if y 0 = y 1 then 2
  else 3

/-- Exact symmetry-class cardinalities `(1, 6, 3, 6)` of the 16 two-round syndrome records. -/
theorem rep3TwoRoundClass_card :
    (Finset.univ.filter (fun y : Fin 2 → Fin 2 → Bool => rep3TwoRoundClass y = 0)).card = 1 ∧
    (Finset.univ.filter (fun y : Fin 2 → Fin 2 → Bool => rep3TwoRoundClass y = 1)).card = 6 ∧
    (Finset.univ.filter (fun y : Fin 2 → Fin 2 → Bool => rep3TwoRoundClass y = 2)).card = 3 ∧
    (Finset.univ.filter (fun y : Fin 2 → Fin 2 → Bool => rep3TwoRoundClass y = 3)).card = 6 := by
  decide

/-- Explicit memoryless i.i.d. MAP decoder on two-round three-qubit syndrome records
(selects `true` = `X_i X_j` on distinct nonzero increments `rep3TwoRoundClass y = 3`, and
`false` = reference class on all other records). -/
def rep3TwoRoundIIDDecoder : RandomizedDecoder (Fin 2 → Fin 2 → Bool) Bool :=
  deterministicDecoder (fun y => decide (rep3TwoRoundClass y = 3))

/-- Exact microscopic evaluation of `rep3JointMass (T := 2)` on ALL 16 two-round syndrome records
for any stationary renewal parameters `(p, r)` with `r 1 = u`. -/
theorem rep3JointMass_two_classify (p u : ℝ) {r : ℕ → ℝ} (hr1 : r 1 = u)
    (y : Fin 2 → Fin 2 → Bool) :
    let a := twoRoundA p u; let b := twoRoundB p u; let c := twoRoundC p u
    rep3JointMass p r y false =
      (match rep3TwoRoundClass y with
       | 0 => a ^ 3 + c ^ 3
       | 1 => b * (a ^ 2 + c ^ 2)
       | 2 => switchWI 3 1 p u
       | 3 => splitWComp 1 a b c) ∧
    rep3JointMass p r y true =
      (match rep3TwoRoundClass y with
       | 0 => 2 * b ^ 3
       | 1 => b ^ 2 * (a + c)
       | 2 => switchWX 3 p u
       | 3 => splitWRep 1 a b c) := by
  dsimp only
  let mkZ2 (y : Fin 2 → Fin 2 → Bool) (c0 c1 : Bool) : Fin 3 → Fin 2 → Bool :=
    fun i t => if t = 0 then xor (rep3RefCorrection (y 0) i) c0
      else xor (rep3RefCorrection (y 1) i) c1
  have hsyn_ref : ∀ (x : Fin 3 → Bool) (s : Fin 2 → Bool),
      rep3Syndrome x = s ↔ ∃ c : Bool, ∀ i : Fin 3, x i = xor (rep3RefCorrection s i) c := by
    intro x s
    constructor
    · intro h
      refine ⟨xor (x 0) (rep3RefCorrection s 0), fun i => ?_⟩
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [rep3Syndrome, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
      fin_cases i <;>
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
        cases hs0 : s 0 <;> cases hs1 : s 1 <;>
        simp [rep3RefCorrection, hx0, hx1, hx2, hs0, hs1] at h0 h1 ⊢
    · rintro ⟨c, hc⟩
      funext j
      fin_cases j
      · simp only [rep3Syndrome, hc]
        cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases c <;> simp [rep3RefCorrection, hs0, hs1]
      · simp only [rep3Syndrome, hc]
        cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases c <;> simp [rep3RefCorrection, hs0, hs1]
  have hmass_cosets : ∀ (y : Fin 2 → Fin 2 → Bool) (ℓ : Bool),
      rep3JointMass p r y ℓ =
        ∑ cs : Bool × Bool,
          if rep3LogicalClass (mkZ2 y cs.1 cs.2) = ℓ then
            multiWordProb p r (mkZ2 y cs.1 cs.2)
          else 0 := by
    intro y ℓ
    unfold rep3JointMass
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun cs _ => mkZ2 y cs.1 cs.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨c0, c1⟩ hcs
      have hcl : rep3LogicalClass (mkZ2 y c0 c1) = ℓ := (Finset.mem_filter.mp hcs).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hcl⟩
      funext t
      fin_cases t
      · exact (hsyn_ref _ _).mpr ⟨c0, fun i => by simp [mkZ2]⟩
      · exact (hsyn_ref _ _).mpr ⟨c1, fun i => by simp [mkZ2]⟩
    · rintro ⟨a0, a1⟩ _ ⟨b0, b1⟩ _ heq
      have h0 := congrFun (congrFun heq 0) 0
      have h1 := congrFun (congrFun heq 0) 1
      simp only [mkZ2, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
      have ha0 : a0 = b0 := by cases rep3RefCorrection (y 0) 0 <;> cases a0 <;> cases b0 <;> simp_all
      have ha1 : a1 = b1 := by cases rep3RefCorrection (y 1) 0 <;> cases a1 <;> cases b1 <;> simp_all
      subst ha0; subst ha1; rfl
    · intro Z hZ
      rcases (Finset.mem_filter.mp hZ).2 with ⟨hrec, hcl⟩
      rcases (hsyn_ref _ _).mp (congrFun hrec 0) with ⟨c0, hc0⟩
      rcases (hsyn_ref _ _).mp (congrFun hrec 1) with ⟨c1, hc1⟩
      have hZeq : Z = mkZ2 y c0 c1 := by
        funext i t; fin_cases t
        · simpa [mkZ2] using hc0 i
        · simpa [mkZ2] using hc1 i
      refine ⟨(c0, c1), ?_, hZeq.symm⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hZeq ▸ hcl⟩
  -- Reduce `y` to its four concrete boolean coordinates `(y 0 0, y 0 1, y 1 0, y 1 1)`.
  let mkY (a0 a1 b0 b1 : Bool) : Fin 2 → Fin 2 → Bool :=
    fun t c => match t, c with
      | 0, 0 => a0
      | 0, 1 => a1
      | 1, 0 => b0
      | 1, 1 => b1
  have hy_eq : y = mkY (y 0 0) (y 0 1) (y 1 0) (y 1 1) := by
    funext t c; fin_cases t <;> fin_cases c <;> rfl
  rw [hy_eq]
  generalize y 0 0 = a0; generalize y 0 1 = a1; generalize y 1 0 = b0; generalize y 1 1 = b1
  have hwp2 : ∀ (x0 x1 : Bool),
      wordProb p r (fun t : Fin 2 => if t = 0 then x0 else x1) =
        match x0, x1 with
        | false, false => twoRoundA p u
        | true,  false => twoRoundB p u
        | false, true  => twoRoundB p u
        | true,  true  => twoRoundC p u := by
    intro x0 x1
    rw [wordProb_two_abc p u hr1]
    simp
  have hmult : ∀ (y' : Fin 2 → Fin 2 → Bool) (c0 c1 : Bool),
      multiWordProb p r (mkZ2 y' c0 c1) =
        wordProb p r (fun t : Fin 2 => if t = 0 then xor (rep3RefCorrection (y' 0) 0) c0 else xor (rep3RefCorrection (y' 1) 0) c1) *
        wordProb p r (fun t : Fin 2 => if t = 0 then xor (rep3RefCorrection (y' 0) 1) c0 else xor (rep3RefCorrection (y' 1) 1) c1) *
        wordProb p r (fun t : Fin 2 => if t = 0 then xor (rep3RefCorrection (y' 0) 2) c0 else xor (rep3RefCorrection (y' 1) 2) c1) := by
    intro y' c0 c1
    unfold multiWordProb
    rw [Fin.prod_univ_three]
  have hpar2 : ∀ z : Fin 2 → Bool, wordParity z = xor (z 0) (z 1) := by
    intro z
    have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    unfold wordParity wordSupport
    rw [h2]
    cases h0 : z 0 <;> cases h1 : z 1 <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]
  have hclsY : ∀ a0 a1 b0 b1 : Bool,
      rep3TwoRoundClass (mkY a0 a1 b0 b1) =
        if !a0 && !a1 && !b0 && !b1 then 0
        else if (!a0 && !a1) || (!b0 && !b1) then 1
        else if (a0 == b0) && (a1 == b1) then 2
        else 3 := by
    intro a0 a1 b0 b1; cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide
  have hlogZ : ∀ (a0 a1 b0 b1 c0 c1 : Bool),
      rep3LogicalClass (mkZ2 (mkY a0 a1 b0 b1) c0 c1) =
        (let e0 := xor (xor (rep3RefCorrection (mkY a0 a1 b0 b1 0) 0) c0)
                       (xor (rep3RefCorrection (mkY a0 a1 b0 b1 1) 0) c1)
         let e1 := xor (xor (rep3RefCorrection (mkY a0 a1 b0 b1 0) 1) c0)
                       (xor (rep3RefCorrection (mkY a0 a1 b0 b1 1) 1) c1)
         let e2 := xor (xor (rep3RefCorrection (mkY a0 a1 b0 b1 0) 2) c0)
                       (xor (rep3RefCorrection (mkY a0 a1 b0 b1 1) 2) c1)
         xor e0 (rep3RefCorrection (fun j => if j = 0 then xor e0 e1 else xor e1 e2) 0)) := by
    intro a0 a1 b0 b1 c0 c1
    unfold rep3LogicalClass rep3TerminalError rep3Syndrome
    simp only [hpar2, mkZ2, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  rw [hmass_cosets, hmass_cosets]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hmult, hwp2, hclsY, hlogZ]
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    constructor <;>
    (simp [switchWI, switchWX, splitWComp, splitWRep, mkY, rep3RefCorrection]; ring)

/-- **Microscopic verification of Supplementary Table S1 (`tab:two_round_classes`)**:
Evaluates the genuine microscopic `rep3JointMass (T := 2)` on the actual stationary renewal
waiting-time laws `iidGeomLaw (1/3)`, `tableS1RefractoryLaw`, `iidGeomLaw (1/4)`, and
`tableS1PersistentLaw`:
1. Exact symmetry-class weights across all 16 two-round records (`1 + 6 + 3 + 6 = 16`) for
   `iidGeomLaw (1/3)` (`(65,16), (34,20), (20,16), (16,20) / 729`) and `tableS1RefractoryLaw`
   (`(126,54), (78,54), (30,54), (30,54) / 1728`).
2. `rep3TwoRoundIIDDecoder` is Bayes-optimal for `iidGeomLaw (1/3)`.
3. Under `tableS1RefractoryLaw`, `rep3TwoRoundIIDDecoder` incurs unconditional block error
   `5/12`, whereas the Bayes-optimal renewal risk is `3/8` (exact excess risk `1/24`), driven by
   the 3 repeated nonzero-syndrome records reversing from `20:16` to `30:54` (`/ 1728`).
4. On the split record `y_split = (H e₁, H e₂)`, `iidGeomLaw (1/4)` gives `(54/4096, 90/4096)`
   (favoring `true = X₁X₂`), whereas `tableS1PersistentLaw` reverses to `(66/4096, 14/4096)`
   (favoring `false = X₃`). -/
theorem table_S1_exact_rational_examples :
    let L_iid3 := iidGeomLaw (p := 1 / 3) (by norm_num) (by norm_num)
    let L_ref := tableS1RefractoryLaw
    let L_iid4 := iidGeomLaw (p := 1 / 4) (by norm_num) (by norm_num)
    let L_per := tableS1PersistentLaw
    let W_iid3 := rep3JointMass (T := 2) L_iid3.rate (returnProb L_iid3.pmf)
    let W_ref := rep3JointMass (T := 2) L_ref.rate (returnProb L_ref.pmf)
    let W_iid4 := rep3JointMass (T := 2) L_iid4.rate (returnProb L_iid4.pmf)
    let W_per := rep3JointMass (T := 2) L_per.rate (returnProb L_per.pmf)
    let y_split : Fin 2 → Fin 2 → Bool := fun t =>
      if t = 0 then rep3Syndrome (supportVec {0}) else rep3Syndrome (supportVec {1})
    (∀ y, rep3TwoRoundClass y = 0 → W_iid3 y false = 65 / 729 ∧ W_iid3 y true = 16 / 729 ∧
        W_ref y false = 126 / 1728 ∧ W_ref y true = 54 / 1728) ∧
    (∀ y, rep3TwoRoundClass y = 1 → W_iid3 y false = 34 / 729 ∧ W_iid3 y true = 20 / 729 ∧
        W_ref y false = 78 / 1728 ∧ W_ref y true = 54 / 1728) ∧
    (∀ y, rep3TwoRoundClass y = 2 → W_iid3 y false = 20 / 729 ∧ W_iid3 y true = 16 / 729 ∧
        W_ref y false = 30 / 1728 ∧ W_ref y true = 54 / 1728) ∧
    (∀ y, rep3TwoRoundClass y = 3 → W_iid3 y false = 16 / 729 ∧ W_iid3 y true = 20 / 729 ∧
        W_ref y false = 30 / 1728 ∧ W_ref y true = 54 / 1728) ∧
    risk W_iid3 rep3TwoRoundIIDDecoder = bayesRisk W_iid3 ∧
    risk W_ref rep3TwoRoundIIDDecoder = 5 / 12 ∧
    bayesRisk W_ref = 3 / 8 ∧
    risk W_ref rep3TwoRoundIIDDecoder - bayesRisk W_ref = 1 / 24 ∧
    (W_iid4 y_split false = 54 / 4096 ∧ W_iid4 y_split true = 90 / 4096) ∧
    (W_per y_split false = 66 / 4096 ∧ W_per y_split true = 14 / 4096) := by
  dsimp only
  set L_iid3 := iidGeomLaw (p := 1 / 3) (by norm_num) (by norm_num)
  set L_ref := tableS1RefractoryLaw
  set L_iid4 := iidGeomLaw (p := 1 / 4) (by norm_num) (by norm_num)
  set L_per := tableS1PersistentLaw
  set W_iid3 := rep3JointMass (T := 2) L_iid3.rate (returnProb L_iid3.pmf)
  set W_ref := rep3JointMass (T := 2) L_ref.rate (returnProb L_ref.pmf)
  set W_iid4 := rep3JointMass (T := 2) L_iid4.rate (returnProb L_iid4.pmf)
  set W_per := rep3JointMass (T := 2) L_per.rate (returnProb L_per.pmf)
  have hI3_rate : L_iid3.rate = 1 / 3 := iidGeomLaw_rate (by norm_num) (by norm_num)
  have hI3_r1 : returnProb L_iid3.pmf 1 = 1 / 3 := iidGeomLaw_returnProb (by norm_num) (by norm_num) 1 le_rfl
  have hR_par := tableS1RefractoryLaw_params
  have hI4_rate : L_iid4.rate = 1 / 4 := iidGeomLaw_rate (by norm_num) (by norm_num)
  have hI4_r1 : returnProb L_iid4.pmf 1 = 1 / 4 := iidGeomLaw_returnProb (by norm_num) (by norm_num) 1 le_rfl
  have hP_par := tableS1PersistentLaw_params
  have hI3 : ∀ y, W_iid3 y false = (match rep3TwoRoundClass y with
      | 0 => 65 / 729 | 1 => 34 / 729 | 2 => 20 / 729 | 3 => 16 / 729) ∧
      W_iid3 y true = (match rep3TwoRoundClass y with
      | 0 => 16 / 729 | 1 => 20 / 729 | 2 => 16 / 729 | 3 => 20 / 729) := by
    intro y
    have hc := rep3JointMass_two_classify (1 / 3) (1 / 3) hI3_r1 y
    dsimp only [W_iid3]
    rw [hI3_rate, hc.1, hc.2]
    generalize rep3TwoRoundClass y = k
    fin_cases k <;>
      simp only [switchWI, switchWX, splitWComp, splitWRep, twoRoundA, twoRoundB, twoRoundC] <;>
      constructor <;> norm_num
  have hR : ∀ y, W_ref y false = (match rep3TwoRoundClass y with
      | 0 => 126 / 1728 | 1 => 78 / 1728 | 2 => 30 / 1728 | 3 => 30 / 1728) ∧
      W_ref y true = (match rep3TwoRoundClass y with
      | 0 => 54 / 1728 | 1 => 54 / 1728 | 2 => 54 / 1728 | 3 => 54 / 1728) := by
    intro y
    have hc := rep3JointMass_two_classify (1 / 3) (1 / 4) hR_par.2 y
    dsimp only [W_ref]
    rw [hR_par.1, hc.1, hc.2]
    generalize rep3TwoRoundClass y = k
    fin_cases k <;>
      simp only [switchWI, switchWX, splitWComp, splitWRep, twoRoundA, twoRoundB, twoRoundC] <;>
      constructor <;> norm_num
  have hrisk_det : ∀ (W : (Fin 2 → Fin 2 → Bool) → Bool → ℝ),
      risk W rep3TwoRoundIIDDecoder =
        ∑ y : Fin 2 → Fin 2 → Bool, if rep3TwoRoundClass y = 3 then W y false else W y true := by
    intro W
    unfold risk rep3TwoRoundIIDDecoder deterministicDecoder
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool]
    by_cases h3 : rep3TwoRoundClass y = 3 <;> simp [h3]
  have hfib : ∀ (g : Fin 4 → ℝ),
      (∑ y : Fin 2 → Fin 2 → Bool, g (rep3TwoRoundClass y)) =
        1 * g 0 + 6 * g 1 + 3 * g 2 + 6 * g 3 := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := rep3TwoRoundClass) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hstep : ∀ k : Fin 4,
        ∑ y ∈ Finset.univ.filter (fun y => rep3TwoRoundClass y = k), g (rep3TwoRoundClass y) =
          ((Finset.univ.filter (fun y => rep3TwoRoundClass y = k)).card : ℝ) * g k := by
      intro k
      rw [Finset.sum_congr rfl fun y hy => congrArg g (Finset.mem_filter.mp hy).2,
        Finset.sum_const, nsmul_eq_mul]
    simp_rw [hstep]
    rw [Fin.sum_univ_four, rep3TwoRoundClass_card.1, rep3TwoRoundClass_card.2.1,
      rep3TwoRoundClass_card.2.2.1, rep3TwoRoundClass_card.2.2.2]
    norm_num
  have hiid_opt : risk W_iid3 rep3TwoRoundIIDDecoder = bayesRisk W_iid3 := by
    rw [hrisk_det, bayesRisk_bool]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(hI3 y).1, (hI3 y).2]
    generalize rep3TwoRoundClass y = k
    fin_cases k <;> simp <;> norm_num
  have href_iid_risk : risk W_ref rep3TwoRoundIIDDecoder = 5 / 12 := by
    rw [hrisk_det]
    have hterm : ∀ y, (if rep3TwoRoundClass y = 3 then W_ref y false else W_ref y true) =
        (match rep3TwoRoundClass y with | 0 => 54 / 1728 | 1 => 54 / 1728 | 2 => 54 / 1728 | 3 => 30 / 1728) := by
      intro y
      rw [(hR y).1, (hR y).2]
      generalize rep3TwoRoundClass y = k
      fin_cases k <;> simp
    simp_rw [hterm]
    rw [hfib (fun k => match k with | 0 => 54 / 1728 | 1 => 54 / 1728 | 2 => 54 / 1728 | 3 => 30 / 1728)]
    norm_num
  have href_bayes : bayesRisk W_ref = 3 / 8 := by
    rw [bayesRisk_bool]
    have hterm : ∀ y, min (W_ref y false) (W_ref y true) =
        (match rep3TwoRoundClass y with | 0 => 54 / 1728 | 1 => 54 / 1728 | 2 => 30 / 1728 | 3 => 30 / 1728) := by
      intro y
      rw [(hR y).1, (hR y).2]
      generalize rep3TwoRoundClass y = k
      fin_cases k <;> norm_num
    simp_rw [hterm]
    rw [hfib (fun k => match k with | 0 => 54 / 1728 | 1 => 54 / 1728 | 2 => 30 / 1728 | 3 => 30 / 1728)]
    norm_num
  have hysplit_cls : rep3TwoRoundClass (fun t : Fin 2 =>
      if t = 0 then rep3Syndrome (supportVec {0}) else rep3Syndrome (supportVec {1})) = 3 := by
    decide
  refine ⟨?_, ?_, ?_, ?_, hiid_opt, href_iid_risk, href_bayes, by rw [href_iid_risk, href_bayes]; norm_num, ?_, ?_⟩
  · intro y hy; rw [(hI3 y).1, (hI3 y).2, (hR y).1, (hR y).2, hy]; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro y hy; rw [(hI3 y).1, (hI3 y).2, (hR y).1, (hR y).2, hy]; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro y hy; rw [(hI3 y).1, (hI3 y).2, (hR y).1, (hR y).2, hy]; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro y hy; rw [(hI3 y).1, (hI3 y).2, (hR y).1, (hR y).2, hy]; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hc := rep3JointMass_two_classify (1 / 4) (1 / 4) hI4_r1
      (fun t => if t = 0 then rep3Syndrome (supportVec {0}) else rep3Syndrome (supportVec {1}))
    dsimp only [W_iid4]
    rw [hI4_rate, hc.1, hc.2, hysplit_cls]
    simp only [splitWComp, splitWRep, twoRoundA, twoRoundB, twoRoundC]
    constructor <;> norm_num
  · have hc := rep3JointMass_two_classify (1 / 4) (3 / 4) hP_par.2
      (fun t => if t = 0 then rep3Syndrome (supportVec {0}) else rep3Syndrome (supportVec {1}))
    dsimp only [W_per]
    rw [hP_par.1, hc.1, hc.2, hysplit_cls]
    simp only [splitWComp, splitWRep, twoRoundA, twoRoundB, twoRoundC]
    constructor <;> norm_num

end RenewalQEC
