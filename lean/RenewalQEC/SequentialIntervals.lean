import RenewalQEC.SequentialCounts

/-! # Exact one-sided Clopper–Pearson limits by test inversion

Take the upper endpoint of the rates whose lower tail is at least α,
including zero, and dually for the lower endpoint. No continuity or
approximate quantile computation is used to prove coverage.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory
namespace Counts
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {p α : ℝ} {X : Ω → ℕ}

def upper (n : ℕ) (α : ℝ) (k : ℕ) :=
  sSup (insert 0 {q : ℝ | q ∈ Set.Icc (0:ℝ) 1 ∧ α ≤ tail n q (· ≤ k)})

def lower (n : ℕ) (α : ℝ) (k : ℕ) :=
  sInf (insert 1 {q : ℝ | q ∈ Set.Icc (0:ℝ) 1 ∧ α ≤ tail n q (k ≤ ·)})

theorem upper_test (h : p ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (hu : upper n α k < p) :
    tail n p (· ≤ k) < α := by
  by_contra! e
  apply hu.not_ge
  refine le_csSup ⟨1,?_⟩ (Set.mem_insert_of_mem _ ⟨h,e⟩)
  rintro q (rfl | hq)
  · exact zero_le_one
  · exact hq.1.2

theorem lower_test (h : p ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (hl : p < lower n α k) :
    tail n p (k ≤ ·) < α := by
  by_contra! e
  apply hl.not_ge
  refine csInf_le ⟨0,?_⟩ (Set.mem_insert_of_mem _ ⟨h,e⟩)
  rintro q (rfl | hq)
  · exact zero_le_one
  · exact hq.1.1

theorem BinCount.upper_valid (h : BinCount μ n p X) (ha : 0 ≤ α) :
    μ.real {ω | upper n α (X ω) < p} ≤ α := by
  classical
  let s := (Finset.range (n+1)).filter fun k => upper n α k < p
  have hm (ω : Ω) (hω : upper n α (X ω) < p) : X ω ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h.bounded ω)),hω⟩
  by_cases hs : s.Nonempty
  · have he := upper_test h.rate (s.max' hs)
      (Finset.mem_filter.mp (s.max'_mem hs)).2
    rw [← h.law] at he
    exact (measureReal_mono (fun ω hω => Finset.le_max' s (X ω) (hm ω hω))).trans he.le
  · have he : {ω | upper n α (X ω) < p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hs ⟨_,hm ω hω⟩
    simpa [he] using ha

theorem BinCount.lower_valid (h : BinCount μ n p X) (ha : 0 ≤ α) :
    μ.real {ω | p < lower n α (X ω)} ≤ α := by
  classical
  let s := (Finset.range (n+1)).filter fun k => p < lower n α k
  have hm (ω : Ω) (hω : p < lower n α (X ω)) : X ω ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h.bounded ω)),hω⟩
  by_cases hs : s.Nonempty
  · have he := lower_test h.rate (s.min' hs)
      (Finset.mem_filter.mp (s.min'_mem hs)).2
    rw [← h.law] at he
    exact (measureReal_mono (fun ω hω => Finset.min'_le s (X ω) (hm ω hω))).trans he.le
  · have he : {ω | p < lower n α (X ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hs ⟨_,hm ω hω⟩
    simpa [he] using ha

end Counts

end
end RenewalQEC.Sequential
