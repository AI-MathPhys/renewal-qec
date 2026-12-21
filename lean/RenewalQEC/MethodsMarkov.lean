import Mathlib.Algebra.BigOperators.Field
import RenewalQEC.MathlibExt.RenewalProcess

/-! # Supplement C.1. Stationary order-k projection

Take C to be the alphabet of k-round contexts and Z the one-round alphabet.
The shift appends a symbol and drops the oldest one. Stationarity is exactly
balance of the two context marginals. Arbitrary finite context encodings work,
including the singleton context when k = 0.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Markov

variable {C Z : Type*} [Fintype C] [Fintype Z] [DecidableEq C] [DecidableEq Z]

def contextMass (W : C → Z → ℝ) (c : C) := ∑ z, W c z

/-- A deterministic fallback makes the kernel total off the support. -/
def kernel (W : C → Z → ℝ) (fallback : Z) (c : C) (z : Z) :=
  if contextMass W c = 0 then (if z = fallback then 1 else 0)
  else W c z / contextMass W c

def shiftLaw (shift : C → Z → C) (W : C → Z → ℝ) (c : C) :=
  ∑ d, ∑ z, if shift d z = c then W d z else 0

def iterate (shift : C → Z → C) (W : C → Z → ℝ) (fallback : Z) : ℕ → C → ℝ
  | 0 => contextMass W
  | n+1 => shiftLaw shift (fun c z => iterate shift W fallback n c * kernel W fallback c z)

omit [Fintype C] [DecidableEq C] in
section
variable (W : C → Z → ℝ) (fallback : Z)

theorem normalized (c : C) : ∑ z, kernel W fallback c z = 1 := by
  by_cases h : contextMass W c = 0
  · simp [kernel, h]
  · simp only [kernel, if_neg h, ← Finset.sum_div]
    exact div_self h

theorem nonnegative (hW : ∀ c z, 0 ≤ W c z) (c : C) (z : Z) :
    0 ≤ kernel W fallback c z := by
  unfold kernel
  split
  · split <;> norm_num
  · exact div_nonneg (hW _ _) (Finset.sum_nonneg fun i _ => hW _ i)

theorem reconstruct (hW : ∀ c z, 0 ≤ W c z) (c : C) (z : Z) :
    contextMass W c * kernel W fallback c z = W c z := by
  by_cases h : contextMass W c = 0
  · have hz : W c z ≤ contextMass W c :=
      Finset.single_le_sum (fun i _ => hW c i) (Finset.mem_univ z)
    rw [h, zero_mul]
    exact le_antisymm (hW _ _) (hz.trans h.le)
  · rw [kernel, if_neg h, mul_div_cancel₀ _ h]

end

variable (W : C → Z → ℝ) (fallback : Z)

/-- Every consecutive (k+1)-block has exactly its original probability. -/
theorem preserves (shift : C → Z → C) (hW : ∀ c z, 0 ≤ W c z)
    (stationary : shiftLaw shift W = contextMass W) (n : ℕ) :
    iterate shift W fallback n = contextMass W ∧
    ∀ c z, iterate shift W fallback n c * kernel W fallback c z = W c z := by
  induction n with
  | zero => exact ⟨rfl, reconstruct W fallback hW⟩
  | succ n ih =>
    have he : iterate shift W fallback (n+1) = contextMass W := by
      rw [iterate, show (fun c z => iterate shift W fallback n c *
        kernel W fallback c z) = W from funext fun c => funext (ih.2 c)]
      exact stationary
    rw [he]
    exact ⟨rfl, reconstruct W fallback hW⟩

end Markov

end
end RenewalQEC.Methods
