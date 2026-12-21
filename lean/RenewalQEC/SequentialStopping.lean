import RenewalQEC.SequentialTesting
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # B.4. Randomized actions and unbounded stopping times

The initial state is sampled using a common private random tape. The
bounded-horizon probabilities and expected acquisition counts are averaged
over that tape. Their limits are the stopped probabilities and expected
counts, so no uniform deterministic bound on the stopping time is needed.
-/
namespace RenewalQEC.Sequential
noncomputable section
open Filter Topology Real

variable {A S Z D : Type}

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {policy : Policy S D A Z} {P Q : Channel A Z} [Fintype A] [DecidableEq A]

/-- Integrability is required only for the bounded truncations. -/
structure Tape (μ : Measure Ω) (policy : Policy S D A Z) (P Q : Channel A Z) where
  seed : Ω → S
  eventA : ∀ e n, Integrable (fun t => policy.hit P e n (seed t)) μ
  eventB : ∀ e n, Integrable (fun t => policy.hit Q e n (seed t)) μ
  count : ∀ a n, Integrable (fun t => policy.visits P a n (seed t)) μ

namespace Tape
variable (T : Tape μ policy P Q)

def probA (e : D → Bool) (n : ℕ) := ∫ t, policy.hit P e n (T.seed t) ∂μ
def probB (e : D → Bool) (n : ℕ) := ∫ t, policy.hit Q e n (T.seed t) ∂μ
def expected (a : A) (n : ℕ) := ∫ t, policy.visits P a n (T.seed t) ∂μ

omit [IsProbabilityMeasure μ] [Fintype A] in
theorem split_A (f g k : D → Bool)
    (h : ∀ d, (if f d then (1:ℝ) else 0) + (if g d then 1 else 0) = if k d then 1 else 0)
    (n : ℕ) : T.probA f n + T.probA g n = T.probA k n := by
  unfold probA
  rw [← integral_add (T.eventA _ _) (T.eventA _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun _ => policy.hit_add _ _ _ _ h _ _))

omit [IsProbabilityMeasure μ] [Fintype A] in
theorem mono_B (f g : D → Bool) (h : ∀ d, f d → g d) (n : ℕ) :
    T.probB f n ≤ T.probB g n :=
  integral_mono (T.eventB _ _) (T.eventB _ _) (fun _ => policy.hit_mono _ _ _ h _ _)

omit [IsProbabilityMeasure μ] [Fintype A] in
theorem expected_nn (a : A) (n : ℕ) : 0 ≤ T.expected a n :=
  integral_nonneg (fun _ => (policy.visits_range _ _ _ _).1)

omit [IsProbabilityMeasure μ] in
theorem cost_integral (w : A → ℝ) (n : ℕ) :
    Integrable (fun t => policy.spend P w n (T.seed t)) μ ∧
    (∫ t, policy.spend P w n (T.seed t) ∂μ) = ∑ a, T.expected a n * w a := by
  simp only [policy.weighted_count]
  have hi (a) := (T.count a n).mul_const (w a)
  constructor
  · exact integrable_finsetSum _ (fun a _ => hi a)
  · rw [integral_finsetSum _ (fun a _ => hi a)]
    simp only [integral_mul_const,expected]

theorem mixed_test (H : Comparison P Q) (e : D → Bool)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    payoff r s 1 (T.probA e n) (T.probB e n) ≤ ∑ i, T.expected i n * information P Q i := by
  have ha := (T.eventA e n).mul_const (log r-log s)
  have hb := (T.eventB e n).mul_const (r-s)
  have hc := integrable_const (μ := μ) (log s+1-s)
  have hi := T.cost_integral (information P Q) n
  have hh := integral_mono ((hc.add ha).sub hb) hi.1 (fun t => by
    simpa only [payoff_expectation] using policy.adaptive_test H e hr hs n (T.seed t) 1 zero_lt_one)
  rw [integral_sub' (hc.add ha) hb,integral_add' hc ha,integral_const,probReal_univ,one_smul,
    integral_mul_const,integral_mul_const,hi.2] at hh
  rw [payoff_expectation]
  exact hh

omit [IsProbabilityMeasure μ] in
theorem expected_cost {N : A → ℝ} (counts : ∀ a, Tendsto (T.expected a) atTop (𝓝 (N a)))
    (c : A → ℝ) :
    Tendsto (fun n => ∫ t, policy.spend P c n (T.seed t) ∂μ) atTop (𝓝 (∑ a, N a*c a)) := by
  have hl := tendsto_finsetSum Finset.univ (fun i _ => (counts i).mul_const (c i))
  exact hl.congr fun n => (T.cost_integral c n).2.symm

theorem stopped_test (H : Comparison P Q) (e : D → Bool)
    {x y r s : ℝ} {N : A → ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : Tendsto (T.probA e) atTop (𝓝 x))
    (hy : ∀ n, T.probB e n ≤ y)
    (counts : ∀ a, Tendsto (T.expected a) atTop (𝓝 (N a))) (hrs : s < r) :
    payoff r s 1 x y ≤ ∑ i, N i * information P Q i := by
  rw [payoff_expectation]
  refine le_of_tendsto_of_tendsto' (((hx.mul_const (log r-log s)).const_add
    (log s+1-s)).sub_const (y*(r-s)))
    (tendsto_finsetSum Finset.univ (fun i _ => (counts i).mul_const (information P Q i))) ?_
  intro n
  refine le_trans ?_ (T.mixed_test H e hr hs n)
  rw [payoff_expectation]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hy n) (sub_nonneg.mpr hrs.le)) _

end Tape

end
end RenewalQEC.Sequential
