import RenewalQEC.GFactorUpper

/-! # G.4–G.5. Finite-horizon bounds restricted to opposite-bit pairs -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor
noncomputable section
open Real Finset
open scoped Classical
variable {I J K H : Type} {v w q r t a : ℝ}

variable {P : Table I J} {Q : Table K H} {e : I → Bool} {f : K → Bool}
variable [Fintype J] [Fintype H]

variable (hp : Covers P e v r) (hq : Covers Q f w r)
include hp hq

theorem mono {z y : I × K → ℝ} (h : ∀ i ∈ pairs e f, z i ≤ y i) (i : I × K) :
    applyPair P Q z i ≤ applyPair P Q y i := by
  refine sum_le_sum fun s _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  by_cases hl : P.prob i.1 s j = 0
  · simp [hl]
  by_cases hr : Q.prob i.2 (reverse s) k = 0
  · simp [hr]
  refine mul_le_mul_of_nonneg_left (h _ ?_) (mul_nonneg (P.mass _ _ _) (Q.mass _ _ _))
  change f (Q.next i.2 (reverse s) k) = !(e (P.next i.1 s j))
  rw [hp.bit _ _ _ hl,hq.bit _ _ _ hr]
  rfl

omit hp hq in
theorem linear (z : I × K → ℝ) (c : ℝ) (i : I × K) :
    applyPair P Q (fun j => c*z j) i = c*applyPair P Q z i := by
  unfold applyPair
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem finite_lower (hv : Valid v q r) (hw : Valid w q r)
    (h1 : Minor P v q r) (h2 : Minor Q w q r)
    {z : I × K → ℝ} (ha : 0 ≤ a) (hz : ∀ i ∈ pairs e f, z i ≤ 1)
    (he : ∀ i ∈ pairs e f, a*z i ≤ applyPair P Q z i) (n : ℕ) :
    ∀ i ∈ pairs e f, a^n*z i ≤ exactValue P Q v w q r n i := by
  induction n with
  | zero =>
    intro i hi
    rw [pow_zero,one_mul,exactValue,value_zero]
    have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
    exact (hz i hi).trans ((le_min (hp.mass i.1) (hq.mass i.2)).trans
      (between ht (sum_nonneg fun u _ => P.nn _ u) (sum_nonneg fun u _ => Q.nn _ u)).1)
  | succ n ih =>
    intro i hi
    rw [pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (he i hi) (pow_nonneg ha n)).trans ?_
    rw [← linear]
    exact (mono hp hq ih i).trans (next_lower hv hw h1 h2 n i)

theorem finite_upper (hv : Valid v q r) (hw : Valid w q r)
    (h1 : Major P v q r) (h2 : Major Q w q r)
    {z : I × K → ℝ} (ha : 0 ≤ a) (hz : ∀ i ∈ pairs e f, 4 ≤ z i)
    (he : ∀ i ∈ pairs e f, applyPair P Q z i ≤ a*z i) (n : ℕ) :
    ∀ i ∈ pairs e f, exactValue P Q v w q r n i ≤ a^n*z i := by
  induction n with
  | zero =>
    intro i hi
    rw [pow_zero,one_mul,exactValue,value_zero]
    have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
    have hu (x : Vec) (a : ℝ) (b : Bool) (h : ∀ k, x k ≤ unitRow a r b k) : ∑ k, x k ≤ 4 := by
      have hcard : Fintype.card (Mask 2) = 4 := by simp [Mask]
      refine le_trans (sum_le_sum (fun k _ => (h k).trans
        (show unitRow a r b k ≤ 1 by unfold unitRow; split <;> norm_num))) ?_
      simp [hcard]
    have hX := hu _ _ _ (hp.dom i.1)
    have hY := hu _ _ _ (hq.dom i.2)
    refine (between ht (sum_nonneg fun k _ => P.nn _ k)
      (sum_nonneg fun k _ => Q.nn _ k)).2.trans ?_
    linarith [hz i hi]
  | succ n ih =>
    intro i hi
    refine (next_upper hv hw h1 h2 n i).trans ((mono hp hq ih i).trans ?_)
    rw [linear,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he i hi) (pow_nonneg ha n)

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor
