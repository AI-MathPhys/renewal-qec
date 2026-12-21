import RenewalQEC.SequentialCoverage

/-! # Supplement B.5. Random risk matrices and anytime certification

Combine the S6 confidence sequence with a simultaneous risk event on the
same probability space. A union bound suffices without sample independence.
The time, issued certificate, risk bounds and decoder may all depend on the
outcome. Diagonal entries of the paired bounds may be zero.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory

variable {Ω Θ A Z J : Type} [MeasurableSpace Ω] [Fintype Θ] [Countable Z]
    [Fintype J] [Nonempty J]

def best (M : Θ → J → ℝ) (i : Θ) := Finset.univ.inf' Finset.univ_nonempty (M i)

namespace Run
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Library Θ A Z} {i : Θ}
    (R : Run μ B i) {α β a b : ℝ}

theorem combined (ha : 0 < α) (bad : Set Ω) (hb : μ.real bad ≤ β)
    (t : Ω → ℕ) (F : Set Ω)
    (sound : ∀ ω ∈ F, ω ∉ bad → i ∉ R.conf α ω (t ω)) :
    μ.real F ≤ α + β := by
  refine (measureReal_mono (μ := μ) (s₂ := R.fails α ∪ bad) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (R.anytime_bound ha) hb))
  intro ω h
  by_cases hz : ω ∈ bad
  · exact Or.inr hz
  · left
    by_contra e
    exact sound ω h hz ((R.mem_conf _ _ _ _).mpr
      fun h' => e (Set.mem_iUnion.mpr ⟨t ω,h'⟩))

theorem S8_paired (ha : 0 < α) (hr : 0 ≤ b) (M : Θ → J → ℝ)
    (L : Ω → Θ → J → ℝ) (U : Ω → Θ → J → J → ℝ)
    (bad : Set Ω) (hb : μ.real bad ≤ β)
    (lo : ∀ ω ∉ bad, ∀ d k, L ω d k ≤ M d k)
    (hi : ∀ ω ∉ bad, ∀ d j k, M d j - M d k ≤ U ω d j k)
    (t : Ω → ℕ) (j : Ω → J) (issue : Set Ω)
    (cert : ∀ ω ∈ issue, ∀ d ∈ R.conf α ω (t ω),
      Finset.univ.sup' Finset.univ_nonempty (U ω d (j ω)) - a - b * best (L ω) d ≤ 0) :
    μ.real {ω | ω ∈ issue ∧ M i (j ω) - best M i > a + b * best M i} ≤ α + β := by
  apply R.combined ha bad hb t
  rintro ω ⟨h,h'⟩ hg hm
  exact h'.not_ge (theorem_S8_uncertain_risk_paired_event M (L ω) (U ω)
    (R.conf α ω (t ω)) i (j ω) hr hm (lo ω hg i) (hi ω hg i _) (cert ω h))

theorem S8_marginal (ha : 0 < α) (hr : 0 ≤ b) (M : Θ → J → ℝ)
    (L H : Ω → Θ → J → ℝ) (bad : Set Ω) (hb : μ.real bad ≤ β)
    (lo : ∀ ω ∉ bad, ∀ d k, L ω d k ≤ M d k)
    (hi : ∀ ω ∉ bad, ∀ d k, M d k ≤ H ω d k)
    (t : Ω → ℕ) (j : Ω → J) (issue : Set Ω)
    (cert : ∀ ω ∈ issue, ∀ d ∈ R.conf α ω (t ω),
      H ω d (j ω) - best (L ω) d - a - b * best (L ω) d ≤ 0) :
    μ.real {ω | ω ∈ issue ∧ M i (j ω) - best M i > a + b * best M i} ≤ α + β := by
  apply R.combined ha bad hb t
  rintro ω ⟨h,h'⟩ hg hm
  exact h'.not_ge (theorem_S8_uncertain_risk_marginal_event M (L ω) (H ω)
    (R.conf α ω (t ω)) i (j ω) hr hm (lo ω hg i) (hi ω hg i _) (cert ω h))

end Run

end
end RenewalQEC.Sequential
