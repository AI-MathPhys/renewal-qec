import RenewalQEC.SequentialMatrix

/-! # Supplement B.5. Clopper–Pearson risk bounds at a selected time -/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory Counts

variable {Ω Θ A Z J : Type} [MeasurableSpace Ω] [Fintype Θ] [Countable Z]
    [Fintype J] [Nonempty J] {n : ℕ} {α β a b : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Library Θ A Z} {i : Θ}

namespace Run
variable (R : Run μ B i)

theorem paired_counts [DecidableEq J] (ha : 0 < α) (hb : 0 ≤ β) (hr : 0 ≤ b)
    (M : Θ → J → ℝ) (P : Θ → J → J → ℝ)
    (N : Θ → J → Ω → ℕ) (D : Θ → J → J → Ω → ℕ)
    (hN : ∀ d j, BinCount μ n (M d j) (N d j))
    (hD : ∀ d j k, k ≠ j → BinCount μ n (P d j k) (D d j k))
    (diff : ∀ d j k, M d j - M d k = P d j k - P d k j)
    (t : Ω → ℕ) (j : Ω → J) (issue : Set Ω)
    (cert : ∀ ω ∈ issue, ∀ d ∈ R.conf α ω (t ω),
      Finset.univ.sup' Finset.univ_nonempty (pairTable n β D ω d (j ω)) -
        a - b * best (lowTable n β N ω) d ≤ 0) :
    μ.real {ω | ω ∈ issue ∧ M i (j ω) - best M i > a + b * best M i} ≤ α + β := by
  letI : Nonempty Θ := ⟨i⟩
  obtain ⟨bad,h,lo,hi⟩ := joint_paired hb M P N D hN hD diff
  exact R.S8_paired ha hr M _ _ bad h lo hi t j issue cert

theorem marginal_counts (ha : 0 < α) (hb : 0 ≤ β) (hr : 0 ≤ b)
    (M : Θ → J → ℝ) (N : Θ → J → Ω → ℕ)
    (hN : ∀ d j, BinCount μ n (M d j) (N d j))
    (t : Ω → ℕ) (j : Ω → J) (issue : Set Ω)
    (cert : ∀ ω ∈ issue, ∀ d ∈ R.conf α ω (t ω),
      upper n (perCell Θ J β) (N d (j ω) ω) - best (lowTable n β N ω) d -
        a - b * best (lowTable n β N ω) d ≤ 0) :
    μ.real {ω | ω ∈ issue ∧ M i (j ω) - best M i > a + b * best M i} ≤ α + β := by
  letI : Nonempty Θ := ⟨i⟩
  let H := fun ω d k => upper n (perCell Θ J β) (N d k ω)
  have hp : 0 ≤ perCell Θ J β := by unfold perCell; positivity
  have he := cells (μ := μ) (α := β) (fun d k => {ω | M d k < lowTable n β N ω d k})
    (fun d k => (hN d k).lower_valid hp)
  have hf := cells (μ := μ) (α := β) (fun d k => {ω | H ω d k < M d k})
    (fun d k => (hN d k).upper_valid hp)
  refine R.S8_marginal ha hr M (lowTable n β N) H _
    ((measureReal_union_le _ _).trans ((add_le_add he hf).trans (by linarith))) ?_ ?_ t j issue cert
  · intro ω h d k
    exact le_of_not_gt fun e => h (Or.inl (Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨k,e⟩⟩))
  · intro ω h d k
    exact le_of_not_gt fun e => h (Or.inr (Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨k,e⟩⟩))

end Run

end
end RenewalQEC.Sequential
