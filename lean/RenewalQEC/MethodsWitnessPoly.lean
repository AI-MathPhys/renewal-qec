import RenewalQEC.NoisySyndromeCSS
import Mathlib.Algebra.Polynomial.BigOperators

/-! # A.4. Bounded polynomial degree of the actual noisy witness experiment -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Readout

variable {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

open Polynomial

def single (p : ℝ) (z : Fin (K + 1) → Bool) : Polynomial ℝ :=
  let B := wordSupport z
  if B = ∅ then Polynomial.C (1 - ((K : ℝ) + 1) * p) + Polynomial.C p * X
  else if B = {0} ∨ B = {Fin.last K} then Polynomial.C p * (1 - X)
  else if B.card = 1 then Polynomial.C p
  else if B = {0, Fin.last K} then Polynomial.C p * X
  else 0

theorem single_degree (p : ℝ) (z : Fin (K + 1) → Bool) :
    (single p z).natDegree ≤ 1 := by
  have hm := (natDegree_C_mul_le p X).trans natDegree_X.le
  unfold single
  dsimp only
  split_ifs
  · exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; decide) hm)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (by simp) natDegree_X.le))
  · simp
  · exact hm
  · simp

theorem single_eval (hK : 2 ≤ K) (p v : ℝ) (z : Fin (K + 1) → Bool) :
    (single p z).eval v = wordProb p (cssDeadTimeRet K v) z := by
  rw [wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v)]
  unfold single
  dsimp only
  split_ifs <;> simp

theorem class_poly (hK : 2 ≤ K) (p q : ℝ) (ℓ : C.LogicalClass) :
    ∃ W : Polynomial ℝ, W.natDegree ≤ n ∧
      ∀ v, rescaledNoisyWitness C P K p v q ℓ = W.eval v := by
  let y := noisyWitnessRecord C P K
  let S := Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
      C.syndrome (terminalErr Z) = y (Fin.last K) ∧
      cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ)
  refine ⟨(∑ Z ∈ S, (∏ i, single p (Z i)) *
    Polynomial.C (noisyReadoutProb q (cumSyndromeRecord C Z) y)) *
    Polynomial.C (p ^ (C.halfDist + 1))⁻¹, ?_, ?_⟩
  · apply (natDegree_mul_C_le _ _).trans
    refine natDegree_sum_le_of_forall_le _ _ fun Z _ => (natDegree_mul_C_le _ _).trans ?_
    apply (natDegree_prod_le _ _).trans
    exact (Finset.sum_le_sum (fun i _ => single_degree p (Z i))).trans (by simp)
  · intro v
    simp only [eval_mul,eval_C,eval_finsetSum,eval_prod,single_eval hK]
    exact div_eq_mul_inv _ _

def contrast (K : ℕ) (p q v : ℝ) : ℝ :=
  rescaledNoisyWitness C P K p v q C.barLClass - rescaledNoisyWitness C P K p v q C.zeroClass

theorem contrast_poly (hK : 2 ≤ K) (p q : ℝ) :
    ∃ W : Polynomial ℝ, W.natDegree ≤ n ∧ ∀ v, contrast C P K p q v = W.eval v := by
  obtain ⟨A,hA,eA⟩ := class_poly C P hK p q C.barLClass
  obtain ⟨B,hB,eB⟩ := class_poly C P hK p q C.zeroClass
  refine ⟨A-B,(natDegree_sub_le _ _).trans (max_le hA hB),fun v => ?_⟩
  rw [contrast,eA,eB,eval_sub]

theorem contrast_limit (hK : 2 ≤ K) {p q : ℕ → ℝ} {κ : ℝ}
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun j => contrast C P K (p j) (q j) v) atTop
      (𝓝 (noisyLimitingMargin C P K κ v)) := by
  have H := noisy_witness_leading_limit C P hK hp hp0 hq hq0 hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [H C.barLClass (ε/2) (half_pos hε), H C.zeroClass (ε/2) (half_pos hε)]
    with j ha hb
  specialize ha v hv
  specialize hb v hv
  simp only [if_neg C.barLClass_ne_zeroClass, if_true] at ha hb
  rw [Real.dist_eq,contrast,noisyLimitingMargin]
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp ha,abs_lt.mp hb])

end Readout
end
end RenewalQEC.Methods
