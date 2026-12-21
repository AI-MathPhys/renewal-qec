import RenewalQEC.SequentialHistory

/-! # B. Theorem S6, simultaneous confidence coverage

The proof charges the true probability of a first crossing to the mixture
mass at that prefix. Summing over descendants works also at support gaps.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω Θ A Z : Type} [MeasurableSpace Ω] [Fintype Θ]

namespace Run
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Library Θ A Z} {j : Θ}
variable (R : Run μ B j) {α : ℝ}

theorem cylinder_mass (l : List Z) : μ.real (R.cyl l) = B.like j l := by
  induction l with
  | nil => simp [R.start,Library.like]
  | cons z l ih => rw [R.conditional,ih,Library.like]

def alert (θ : Θ) (α : ℝ) (l : List Z) :=
  {ω | ω ∈ R.cyl l ∧ ¬ B.retained θ α l}

def through (θ : Θ) (α : ℝ) (l : List Z) : ℕ → Set Ω
  | 0 => R.alert θ α l
  | n+1 => R.alert θ α l ∪ ⋃ z, through θ α (z::l) n

def conf (α : ℝ) (ω : Ω) (n : ℕ) : Finset Θ := by
  classical
  exact Finset.univ.filter (fun θ => ω ∉ R.through θ α [] n)

def fails (α : ℝ) := ⋃ n, R.through j α [] n

omit [IsProbabilityMeasure μ] in
theorem mem_conf (α : ℝ) (ω : Ω) (n : ℕ) (θ : Θ) :
    θ ∈ R.conf α ω n ↔ ω ∉ R.through θ α [] n := by
  classical
  simp [conf]

omit [IsProbabilityMeasure μ] in
theorem descendants (θ : Θ) (α : ℝ) (l : List Z) (n : ℕ) :
    R.through θ α l n ⊆ R.cyl l := by
  induction n generalizing l with
  | zero => exact fun _ h => h.1
  | succ n ih =>
    rw [through]
    refine Set.union_subset (fun _ h => h.1) ?_
    exact (Set.iUnion_mono fun z => ih (z::l)).trans (R.refineCyl l).le

omit [IsProbabilityMeasure μ] in
theorem increasing (θ : Θ) (α : ℝ) (l : List Z) : Monotone (R.through θ α l) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing l with
  | zero => rw [through,through]; exact Set.subset_union_left
  | succ n ih =>
    rw [through,through]
    exact Set.union_subset_union_right _ (Set.iUnion_mono fun z => ih (z::l))

omit [IsProbabilityMeasure μ] in
theorem running_test (θ : Θ) (α : ℝ) (ω : Ω) (n : ℕ) :
    θ ∈ R.conf α ω n ↔ ∀ l : List Z, l.length ≤ n → ω ∈ R.cyl l → B.retained θ α l := by
  have aux (k : ℕ) (l : List Z) : ω ∉ R.through θ α l k ↔
      ∀ w : List Z, w.length ≤ k → ω ∈ R.cyl (w ++ l) → B.retained θ α (w ++ l) := by
    induction k generalizing l with
    | zero =>
      rw [through]
      constructor
      · intro h w hw hw'
        have : w = [] := List.length_eq_zero_iff.mp (by omega)
        subst w
        exact Classical.byContradiction fun hn => h ⟨hw',hn⟩
      · exact fun h hm => hm.2 (h [] le_rfl hm.1)
    | succ k ih =>
      rw [through,Set.mem_union,not_or,Set.mem_iUnion,not_exists]
      constructor
      · rintro ⟨h0,hh⟩ w hw hw'
        induction w using List.reverseRecOn with
        | nil => exact Classical.byContradiction fun hn => h0 ⟨hw',hn⟩
        | append_singleton w z _ =>
          simp only [List.append_assoc,List.singleton_append] at hw' ⊢
          apply (ih (z::l)).mp (hh z) w _ hw'
          simpa using hw
      · intro h
        refine ⟨fun hm => hm.2 (h [] (Nat.zero_le _) hm.1),fun z => (ih _).mpr ?_⟩
        intro w hw hw'
        simpa using h (w ++ [z]) (by simpa using hw) (by simpa using hw')
  rw [mem_conf,aux]
  simp

omit [IsProbabilityMeasure μ] in
theorem test_ratio (θ : Θ) (ha : 0 < α) (ω : Ω) (n : ℕ) :
    θ ∈ R.conf α ω n ↔ ∀ l : List Z, l.length ≤ n → ω ∈ R.cyl l →
      0 < B.like θ l ∧ B.mix l / B.like θ l < 1/α := by
  rw [R.running_test]
  constructor
  · intro h l hl hc
    have hs := h l hl hc
    have ht : 0 < B.like θ l := (mul_nonneg ha.le (B.mix_nn l)).trans_lt hs
    exact ⟨ht,(B.ratio_iff θ ha l ht).mp hs⟩
  · intro h l hl hc
    obtain ⟨ht,he⟩ := h l hl hc
    exact (B.ratio_iff θ ha l ht).mpr he

variable [Countable Z]

omit [IsProbabilityMeasure μ] in
theorem measurable_crossing (θ : Θ) (α : ℝ) (l : List Z) (n : ℕ) :
    MeasurableSet (R.through θ α l n) := by
  have h (s : List Z) : MeasurableSet (R.alert θ α s) := by
    by_cases e : B.retained θ α s <;> simp [alert,e,R.measurable]
  induction n generalizing l with
  | zero => exact h _
  | succ n ih => exact (h l).union (MeasurableSet.iUnion fun z => ih (z::l))

theorem prefix_bound (ha : 0 < α) (l : List Z) (n : ℕ) :
    μ.real (R.through j α l n) ≤ α * B.mix l := by
  have h (s : List Z) (k : ℕ) (hs : ¬ B.retained j α s) :
      μ.real (R.through j α s k) ≤ α * B.mix s := by
    refine (measureReal_mono (R.descendants j α s k)).trans ?_
    rw [R.cylinder_mass]
    exact le_of_not_gt hs
  induction n generalizing l with
  | zero =>
    by_cases e : B.retained j α l
    · simpa [through,alert,e] using mul_nonneg ha.le (B.mix_nn l)
    · exact h l 0 e
  | succ n ih =>
    by_cases e : B.retained j α l
    · rw [through,show R.alert j α l = ∅ by simp [alert,e],Set.empty_union]
      exact countable_budget ((B.mix_sum l).mul_left α) (fun z => ih (z::l))
    · exact h l _ e

theorem anytime_bound (ha : 0 < α) : μ.real (R.fails α) ≤ α := by
  rw [← ENNReal.ofReal_le_ofReal_iff ha.le,ofReal_measureReal,fails,
    (R.increasing j α []).measure_iUnion]
  refine iSup_le fun n => ?_
  rw [← ofReal_measureReal (μ := μ) (s := R.through j α [] n)]
  exact ENNReal.ofReal_le_ofReal (by simpa [B.mix_nil] using R.prefix_bound ha [] n)

theorem S6_coverage (ha : 0 < α) :
    1-α ≤ μ.real {ω | ∀ n, j ∈ R.conf α ω n} := by
  have he : {ω | ∀ n, j ∈ R.conf α ω n} = (R.fails α)ᶜ := by
    ext ω; simp [fails,mem_conf]
  rw [he,fails,measureReal_compl (MeasurableSet.iUnion fun n => R.measurable_crossing j α [] n),
    probReal_univ]
  exact sub_le_sub_left (R.anytime_bound ha) _

variable {Y L : Type} [Fintype Y] [Fintype L] [Nonempty L]

/-- The joint event of certification and excess risk. Pointwise selection
of a randomized decoder and time is allowed, even without predictability. -/
theorem S6_stopping (ha : 0 < α) (W : Θ → Y → L → ℝ)
    (time : Ω → ℕ) (rule : Ω → RandomizedDecoder Y L)
    (issue : Set Ω) (absTol relTol : ℝ)
    (valid : ∀ ω ∈ issue, ∃ hn : (R.conf α ω (time ω)).Nonempty,
      (R.conf α ω (time ω)).sup' hn (fun θ =>
        risk (W θ) (rule ω) - bayesRisk (W θ) - absTol - relTol * bayesRisk (W θ)) ≤ 0) :
    μ.real {ω | ω ∈ issue ∧ risk (W j) (rule ω) - bayesRisk (W j) >
        absTol + relTol * bayesRisk (W j)} ≤ α := by
  refine le_trans (measureReal_mono ?_) (R.anytime_bound ha)
  rintro ω ⟨hi,hb⟩
  by_contra hf
  have hm : j ∈ R.conf α ω (time ω) := (R.mem_conf _ _ _ _).mpr
    (fun h => hf (Set.mem_iUnion.mpr ⟨time ω,h⟩))
  obtain ⟨hn,hu⟩ := valid ω hi
  have hs := (Finset.le_sup' (fun θ => risk (W θ) (rule ω) - bayesRisk (W θ) -
    absTol - relTol * bayesRisk (W θ)) hm).trans hu
  linarith

end Run

end
end RenewalQEC.Sequential
