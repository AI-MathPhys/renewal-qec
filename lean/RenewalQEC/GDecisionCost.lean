import RenewalQEC.GAcquisition

/-! # Theorem S11. Disjoint acceptable rules force distinguishability -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : Type*}

/-- D may itself consist of randomized decoders. The tape already includes
all private randomization used by the procedure. -/
def ok (out : S → Option D) (U : Set D) : Set S :=
  {x | ∃ d ∈ U, out x = some d}

def err (out : S → Option D) (U : Set D) : Set S :=
  {x | ∃ d ∉ U, out x = some d}

theorem distinguish {out : S → Option D} {U V : Set D} (sep : Disjoint U V)
    (hm : MeasurableSet (ok out U)) {α β : ℝ}
    (ea : μ.real (err out U) ≤ α) (eb : ν.real (err out V) ≤ α)
    (skip : μ.real {x | out x = none} ≤ β) :
    1-α-β ≤ μ.real (ok out U) ∧ ν.real (ok out U) ≤ α := by
  have h : (ok out U)ᶜ ⊆ err out U ∪ {x | out x = none} := by
    intro x hx
    cases e : out x with
    | none => exact Or.inr e
    | some d => exact Or.inl ⟨d,fun hu => hx ⟨d,hu,e⟩,e⟩
  have hh := (measureReal_mono (μ := μ) h).trans ((measureReal_union_le _ _).trans
    (add_le_add ea skip))
  rw [probReal_compl_eq_one_sub hm] at hh
  refine ⟨by linarith,le_trans (measureReal_mono ?_) eb⟩
  rintro x ⟨d,hd,e⟩
  exact ⟨d,fun hv => Set.disjoint_left.mp sep hd hv,e⟩

variable (T : Plan S Z A) [∀ a, IsProbabilityMeasure (P a)] [∀ a, IsProbabilityMeasure (Q a)]
variable (seed : Shared T μ ν) (p : Draws T μ P) (q : Draws T ν Q)
    (ac : ∀ a, P a ≪ Q a) (hi : ∀ a, Integrable (llr (P a) (Q a)) (P a))
    (hc : ∀ a, counts T μ a ≠ ∞) {out : S → Option D} {U V : Set D}
    (sep : Disjoint U V) (hm : MeasurableSet (ok out U))
include seed p q ac hi hc sep hm

theorem S11 [Nonempty A] {α β : ℝ} (ha : 0 < α) (hb : 0 ≤ β) (hg : α < 1-α-β)
    (ea : μ.real (err out U) ≤ α) (eb : ν.real (err out V) ≤ α)
    (skip : μ.real {x | out x = none} ≤ β)
    {cost : A → ℝ} (hcost : ∀ a, 0 < cost a) :
    binaryKL (1-α-β) α ≤ ∑ a, (counts T μ a).toReal * (klDiv (P a) (Q a)).toReal ∧
    (∫ x, price T cost x ∂μ) = ∑ a, (counts T μ a).toReal * cost a ∧
    0 < best P Q cost ∧ binaryKL (1-α-β) α / best P Q cost ≤ ∫ x, price T cost x ∂μ := by
  obtain ⟨hu,hv⟩ := distinguish sep hm ea eb skip
  obtain ⟨h,hint,_⟩ := identity T seed p q ac hi hc
  have hp : 1-α-β < 1 := by linarith
  exact price_lower T seed p q ac hi hc hcost (binary_strict ha hg hp)
    (binary_event h hint hm ha hg hp hu hv)

omit hi hc in
theorem zero_error {β : ℝ} (hg : β < 1)
    (ea : μ.real (err out U) ≤ 0) (eb : ν.real (err out V) ≤ 0)
    (skip : μ.real {x | out x = none} ≤ β) : False := by
  obtain ⟨hu,hv⟩ := distinguish sep hm ea eb skip
  have h := (derivative T (prefixes T p q ac seed)).1
  have hn : ν (ok out U) = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
    (le_antisymm hv measureReal_nonneg)
  have hz : μ.real (ok out U) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr (h hn)
  linarith

end
end RenewalQEC.Sequential.Transcript
