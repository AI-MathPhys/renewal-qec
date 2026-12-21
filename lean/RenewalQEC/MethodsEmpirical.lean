import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Validation scores, regression specifications and the reset contrast

The scores use finite arrays of predictions. The regressions describe model
curves. No goodness of fit, hardware values or physical threshold is assumed.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Scores

variable {N : ℕ} {E L : Type} [DecidableEq E] [DecidableEq L]

def flip (a b : Fin N → L) : ℝ :=
  (∑ i, if a i ≠ b i then (1:ℝ) else 0) / N

theorem frequency (a b : Fin N → L) :
    flip a b = ((Finset.univ.filter fun i => a i ≠ b i).card : ℝ) / N := by
  unfold flip
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem guard (a b truth : Fin N → L) :
    |flip a truth - flip b truth| ≤ flip a b ∧ flip a b ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold flip
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : a i = b i
    · simp [h]
    · simp only [if_pos h]
      split_ifs <;> norm_num
  · rw [frequency]
    refine ⟨by positivity,div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

def leaveOut (D : Finset E → Fin N → L) (base additions : Finset E) (e : E) :=
  flip (D ((base ∪ additions).erase e)) (D (base ∪ additions))

def addOne (D : Finset E → Fin N → L) (base : Finset E) (e : E) :=
  flip (D (insert e base)) (D base)

theorem impact (D : Finset E → Fin N → L) (base additions : Finset E) (e : E)
    (truth : Fin N → L) :
    |flip (D ((base ∪ additions).erase e)) truth - flip (D (base ∪ additions)) truth| ≤
      leaveOut D base additions e ∧
    |flip (D (insert e base)) truth - flip (D base) truth| ≤ addOne D base e :=
  ⟨(guard _ _ truth).1,(guard _ _ truth).1⟩

/-- Scores of both individual additions can vanish although the joint
change corrects every error on the validation set. -/
theorem interaction :
    ∃ D : Finset Bool → Fin 1 → Bool,
      (∀ e, addOne D ∅ e = 0) ∧ flip (D ∅) (D {true,false}) = 1 := by
  let D : Finset Bool → Fin 1 → Bool := fun s _ => decide (s.card = 2)
  refine ⟨D,fun e => ?_,?_⟩
  · simp [D,addOne,flip]
  · simp [D,flip]

def logistic (t : ℝ) := 1 / (1 + Real.exp (-t))
def curve (a b c pc ν : ℝ) (d : ℕ) (p : ℝ) :=
  let x := (p-pc) * (d:ℝ) ^ (1/ν)
  logistic (a + b*x + c*x^2)

theorem crossover (a b c pc ν : ℝ) (d : ℕ) : curve a b c pc ν d pc = logistic a := by
  simp [curve]

theorem range (a b c pc ν : ℝ) (d : ℕ) (p : ℝ) :
    curve a b c pc ν d p ∈ Set.Ioo (0:ℝ) 1 := by
  unfold curve logistic
  dsimp only
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (Real.exp_pos _))⟩

def suppression (c Λ : ℝ) (d : ℕ) := Real.exp (c - ((d:ℝ)+1)/2 * Real.log Λ)

theorem suppression_ratio (c : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d : ℕ) :
    suppression c Λ (d+2) = suppression c Λ d / Λ ∧
    (suppression c Λ (d+2) < suppression c Λ d ↔ 1 < Λ) := by
  have he : suppression c Λ (d+2) = suppression c Λ d / Λ := by
    unfold suppression
    push_cast
    rw [show c - ((d:ℝ)+2+1)/2 * Real.log Λ = c - ((d:ℝ)+1)/2 * Real.log Λ - Real.log Λ
      by ring,Real.exp_sub,Real.exp_log hΛ]
  refine ⟨he,?_⟩
  rw [he,div_lt_iff₀ hΛ]
  have h : 0 < suppression c Λ d := Real.exp_pos _
  simpa using (show suppression c Λ d * 1 < suppression c Λ d * Λ ↔ 1 < Λ from
    mul_lt_mul_iff_right₀ h)

def roundError (A ε : ℝ) (T : ℕ) := (1 - A*(1-2*ε)^T)/2

theorem accumulation {A ε : ℝ} (ha : 0 < A) (he : ε < 1/2) (T : ℕ) :
    Real.log (1-2*roundError A ε T) = Real.log A + T*Real.log (1-2*ε) ∧
    roundError A ε (T+1) = ε + (1-2*ε) * roundError A ε T := by
  have hp : 0 < 1-2*ε := by linarith
  constructor
  · rw [show 1-2*roundError A ε T = A*(1-2*ε)^T by unfold roundError; ring,
      Real.log_mul ha.ne' (pow_pos hp _).ne',Real.log_pow]
  · unfold roundError
    rw [pow_succ]
    ring

def reset (a b c d : ℝ) := (a-b)-(c-d)

theorem reset_identity (a b c d : ℝ) :
    reset a b c d = (a-c)-(b-d) ∧ (reset a b c d > 0 ↔ c-d < a-b) := by
  unfold reset
  exact ⟨by ring,sub_pos⟩

end Scores

end
end RenewalQEC.Methods
