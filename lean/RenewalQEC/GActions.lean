import RenewalQEC.SequentialZeroError
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # C.4. Stopped transcripts with measurable observations
A transcript contains the private tape and the stopped history. Truncation
leaves the tape and the prefix up to time n. It fixes a completed transcript.
The observation at time n is indexed from zero. No draw is made at or after τ.
-/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}

structure Plan (S Z A : Type*) [MeasurableSpace S] [MeasurableSpace Z] where
  τ : S → ℕ
  past : ℕ → S → S
  take : ℕ → A → Set S
  obs : ℕ → S → Z
  next : ℕ → A → S × Z → S
  trunc : ∀ n, Measurable (past n)
  chooses : ∀ n a, MeasurableSet (take n a)
  reads : ∀ n, Measurable (obs n)
  updates : ∀ n a, Measurable (next n a)
  consistent : ∀ {i n}, i ≤ n → ∀ x, past i (past n x) = past i x
  completed : ∀ n x, τ x ≤ n → past n x = x
  live : ∀ n x, n < τ x ↔ ∃ a, x ∈ take n a
  unique : ∀ {n a b x}, x ∈ take n a → x ∈ take n b → a = b
  predictable : ∀ n a x, past n x ∈ take n a ↔ x ∈ take n a
  visible : ∀ n x, obs n (past (n+1) x) = obs n x
  append : ∀ n a x, x ∈ take n a → past (n+1) x = next n a (past n x,obs n x)

variable (T : Plan S Z A)

/-- The conditional observation hypothesis in integral form. -/
def Draws (μ : Measure S) (P : A → Measure Z) :=
  ∀ n a (g : S × Z → ℝ≥0∞), Measurable g →
    (∫⁻ x in T.take n a, g (T.past n x,T.obs n x) ∂μ) =
      ∫⁻ x in T.take n a, ∫⁻ z, g (T.past n x,z) ∂P a ∂μ

def done (n : ℕ) : Set S := {x | T.τ x ≤ n}

omit [Fintype A] in
theorem stopped (n : ℕ) (x : S) : x ∈ done T n ↔ ∀ a, x ∉ T.take n a := by
  simp only [done,Set.mem_setOf_eq,← not_lt,T.live,not_exists]

theorem done_meas (n : ℕ) : MeasurableSet (done T n) := by
  rw [show done T n = ⋂ a, (T.take n a)ᶜ by ext x; simp only [Set.mem_iInter,
    Set.mem_compl_iff,stopped]]
  exact MeasurableSet.iInter fun a => (T.chooses n a).compl

omit [Fintype A] in
theorem done_past (n : ℕ) (x : S) : T.past n x ∈ done T n ↔ x ∈ done T n := by
  simp only [stopped,T.predictable]

theorem partition (n : ℕ) (f : S → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = (∫⁻ x in done T n, f x ∂μ) +
      ∑ a, ∫⁻ x in T.take n a, f x ∂μ := by
  rw [← lintegral_add_compl f (done_meas T n)]
  have he : (done T n)ᶜ = ⋃ a, T.take n a := by
    ext x
    simp only [done,Set.mem_compl_iff,Set.mem_setOf_eq,not_le,T.live,Set.mem_iUnion]
  rw [he,lintegral_iUnion (T.chooses n) (fun _ _ h => Set.disjoint_left.mpr fun _ ha hb =>
    h (T.unique ha hb)),tsum_fintype]

def step (P Q : A → Measure Z) (i : ℕ) (x : S) :=
  (done T i).indicator (fun _ => (1 : ℝ≥0∞)) x +
    ∑ a, (T.take i a).indicator (fun y => (P a).rnDeriv (Q a) (T.obs i y)) x

def weight (P Q : A → Measure Z) (n : ℕ) (x : S) :=
  ∏ i ∈ Finset.range n, step T P Q i x

theorem step_take {n : ℕ} {a : A} {x : S} (ha : x ∈ T.take n a) :
    step T P Q n x = (P a).rnDeriv (Q a) (T.obs n x) := by
  rw [step,Set.indicator_of_notMem (show x ∉ done T n from fun h => (stopped T n x).mp h a ha),
    zero_add,Finset.sum_eq_single a]
  · exact Set.indicator_of_mem ha _
  · exact fun b _ h => Set.indicator_of_notMem (fun hb => h (T.unique hb ha)) _
  · simp

theorem step_done {n : ℕ} {x : S} (h : x ∈ done T n) : step T P Q n x = 1 := by
  rw [step,Set.indicator_of_mem h,Finset.sum_eq_zero (fun a _ =>
    Set.indicator_of_notMem ((stopped T n x).mp h a) _),add_zero]

theorem step_meas (n : ℕ) : Measurable (step T P Q n) :=
  (measurable_const.indicator (done_meas T n)).add (Finset.measurable_fun_sum _ fun a _ =>
    (((P a).measurable_rnDeriv (Q a)).comp (T.reads n)).indicator (T.chooses n a))

theorem weight_meas (n : ℕ) : Measurable (weight T P Q n) :=
  Finset.measurable_fun_prod _ fun i _ => step_meas T i

theorem weight_past (n : ℕ) (x : S) : weight T P Q n (T.past n x) = weight T P Q n x := by
  apply Finset.prod_congr rfl
  intro i hi
  have h : i+1 ≤ n := Finset.mem_range.mp hi
  have he : T.obs i (T.past n x) = T.obs i x := by
    rw [← T.visible i (T.past n x),T.consistent h,T.visible]
  have ha (a) : T.past n x ∈ T.take i a ↔ x ∈ T.take i a := by
    rw [← T.predictable i a (T.past n x),T.consistent (by omega : i ≤ n),T.predictable]
  by_cases hx : i < T.τ x
  · obtain ⟨a,hb⟩ := (T.live i x).mp hx
    rw [step_take T hb,step_take T ((ha a).mpr hb),he]
  have hd : x ∈ done T i := le_of_not_gt hx
  rw [step_done T hd,step_done T ((stopped T i _).mpr fun a => mt (ha a).mp
    ((stopped T i _).mp hd a))]

end
end RenewalQEC.Sequential.Transcript
