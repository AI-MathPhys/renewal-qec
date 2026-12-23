import RenewalQEC.SequentialCoverage

/-! # C.3. Ville's bound includes a nonattained supremum over all times -/
namespace RenewalQEC.Sequential.Run
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Classical

variable {Ω Θ A Z : Type} [MeasurableSpace Ω] [Fintype Θ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Library Θ A Z} {j : Θ}
variable (R : Run μ B j)

/-- Infinite on a zero truth prefix, including the null case of zero mixture. -/
def peak (ω : Ω) : ℝ≥0∞ :=
  ⨆ l : List Z, ⨆ _ : ω ∈ R.cyl l,
    if 0 < B.like j l then ENNReal.ofReal (B.mix l / B.like j l) else ⊤

omit [IsProbabilityMeasure μ] in
theorem bound_peak {ω : Ω} {β : ℝ} (hb : 0 < β) (h : ω ∉ R.fails β) :
    R.peak ω ≤ ENNReal.ofReal (1/β) := by
  refine iSup_le fun l => iSup_le fun hl => ?_
  have hc := (R.mem_conf β ω l.length j).mpr (fun e => h (Set.mem_iUnion.mpr ⟨_,e⟩))
  obtain ⟨hp,he⟩ := (R.test_ratio j hb ω _).mp hc l le_rfl hl
  rw [if_pos hp]
  exact ENNReal.ofReal_le_ofReal he.le

variable [Countable Z]

theorem ville {α : ℝ} (ha : 0 < α) :
    μ.real {ω | ENNReal.ofReal (1/α) ≤ R.peak ω} ≤ α := by
  apply le_of_forall_gt
  intro b hb
  obtain ⟨β,hβ,hb'⟩ := exists_between hb
  have h := ha.trans hβ
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (R.anytime_bound h)) hb'
  intro ω hw
  by_contra he
  have hs := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 1/α)).mpr
    (one_div_lt_one_div_of_lt ha hβ)
  exact hs.not_ge (le_trans hw (R.bound_peak h he))

end
end RenewalQEC.Sequential.Run
