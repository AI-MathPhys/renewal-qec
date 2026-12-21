import RenewalQEC.DistanceMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # F.4. Existence of a common tilt and small positive readout interval -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {X I : Type*} [Fintype X] [Fintype I]

/-- Either the shift loses support of positive mass or its expected log
likelihood ratio is negative. Zero ratios are handled by right limits. -/
def favorable (ν R : X → ℝ) : Prop :=
  (∃ x, 0 < ν x ∧ R x = 0) ∨ (∀ x, 0 < R x) ∧ ∑ x, ν x * Real.log (R x) < 0

theorem moment_below_one {ν R : X → ℝ} (hν : ∀ x, 0 ≤ ν x) (hn : ∑ x, ν x = 1)
    (hf : favorable ν R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∑ x, ν x * (R x)^t < 1 := by
  rcases hf with ⟨z,hz,h0⟩ | ⟨hpos,hlog⟩
  · let g := fun x (t : ℝ) => if R x = 0 then (0:ℝ) else ν x * (R x)^t
    have hg (x) : ContinuousAt (g x) 0 := by
      by_cases he : R x = 0
      · simp [g, he, continuousAt_const]
      · simp only [g, he, ↓reduceIte]
        exact continuousAt_const.mul (continuousAt_const.rpow continuousAt_id (Or.inl he))
    have h : ContinuousAt (fun t => ∑ x, g x t) 0 :=
      tendsto_finsetSum _ fun x _ => hg x
    have hlt : ∑ x, g x 0 < 1 := by
      rw [← hn]
      refine Finset.sum_lt_sum (fun x _ => ?_) ⟨z, Finset.mem_univ z, ?_⟩
      · simp only [g, Real.rpow_zero, mul_one]
        split
        · exact hν x
        · exact le_rfl
      · simp [g,h0,hz]
    filter_upwards [tendsto_nhdsWithin_of_tendsto_nhds h |>.eventually_lt_const hlt,
      self_mem_nhdsWithin] with t ht ht'
    apply lt_of_eq_of_lt _ ht
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases he : R x = 0
    · simp [g, he, Real.zero_rpow (ne_of_gt (show 0 < t from ht'))]
    · simp [g, he]
  · have hd : HasDerivAt (fun t : ℝ => ∑ x, ν x * (R x)^t)
        (∑ x, ν x * Real.log (R x)) 0 := by
      apply HasDerivAt.fun_sum
      intro x _
      simpa using (((hasDerivAt_id' (0:ℝ)).const_rpow (hpos x)).const_mul (ν x))
    filter_upwards [hd.tendsto_slope_zero_right.eventually_lt_const hlog,
      self_mem_nhdsWithin] with t ht ht'
    simp only [zero_add, Real.rpow_zero, mul_one, hn, smul_eq_mul] at ht
    exact sub_neg.mp (neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt (show 0 < t from ht'))))

/-- A single t works for all shifts simultaneously, without choosing a
different exponent at each site or distance. -/
theorem common_tilt [Nonempty I] {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) (hn : ∑ x, ν x = 1)
    {R : X → I → ℝ} (hR : ∀ x i, 0 ≤ R x i) (hf : ∀ i, favorable ν (fun x => R x i)) :
    ∃ t m : ℝ, 0 < t ∧ t < 1 ∧ 0 ≤ m ∧ m < 1 ∧ ∀ i, ∑ x, ν x * (R x i)^t ≤ m := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ∑ x, ν x * (R x i)^t < 1 :=
    eventually_all.mpr fun i => moment_below_one hν hn (hf i)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨t,ht,ht',ht''⟩ := (h.and (hp.and hl)).exists
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ∑ x, ν x * (R x i)^t) Finset.univ_nonempty
  exact ⟨t,_,ht',ht'',Finset.sum_nonneg fun x _ =>
    mul_nonneg (hν x) (Real.rpow_nonneg (hR x i) t),ht i,fun j => hi j (Finset.mem_univ j)⟩

def oracleRate (K : ℕ) (H q : ℝ) := H*(1+2*Real.sqrt (q*(1-q)))^K
def cleanRate (K : ℕ) (a q : ℝ) := a*(1-q)^K

/-- The open neighborhood is obtained by continuity, including the
fractional power at q=0. The argument only needs a row sum bound. -/
theorem small_readout (K : ℕ) {m t H a : ℝ} (hm : m < 1) (ht : 0 < t) (gap : H < a) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 ≤ q → q < q₀ →
      q < 1/2 ∧ m * (1+(q/(1-q))^t)^K < 1 ∧ oracleRate K H q < cleanRate K a q := by
  have hq : Tendsto (fun q : ℝ => q) (𝓝 0) (𝓝 0) := tendsto_id
  have hc := hq.const_sub 1
  have ht1 := ((((hq.div hc (by norm_num)).rpow_const (Or.inr ht.le)).const_add 1).pow K).const_mul m
  have ht2 := (((((hq.mul hc).sqrt).const_mul 2).const_add 1).pow K).const_mul H
  have ht3 := (hc.pow K).const_mul a
  simp only [sub_zero, zero_div, Real.zero_rpow ht.ne', add_zero, one_pow, mul_one,
    Real.sqrt_zero, mul_zero] at ht1 ht2 ht3
  have h : ∀ᶠ q in 𝓝 (0:ℝ), q < 1/2 ∧ m * (1+(q/(1-q))^t)^K < 1 ∧
      oracleRate K H q < cleanRate K a q :=
    (hq.eventually_lt_const (by norm_num)).and
      ((ht1.eventually_lt_const hm).and (ht2.eventually_lt ht3 gap))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ,hδ,fun q h0 h1 => hh (by simpa [Real.dist_eq, abs_of_nonneg h0] using h1)⟩

end
end RenewalQEC.Distance
