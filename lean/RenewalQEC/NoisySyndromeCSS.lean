import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue
import RenewalQEC.CSSRelativeRisk

/-!
# Robustness to Imperfect Syndrome Extraction & Joint Noise Scaling (Theorem S2, Corollary S3)

This file formalizes **Theorem S2** (`thm:supp_noisy_css`, original Lean identifier
`theorem_S6_noisy_relative_minimax`), **Corollary S3** (`cor:supp_joint_scaling_dichotomy`), and
the exact asymptotic proportional-noise plateau `10 / 71` on the three-qubit repetition code
(SI Section A.4) from *Temporal fault memory and the limits of local noise calibration in quantum
error correction*.

## Main results

1. **Phenomenological noisy syndrome extraction & `K`-round indistinguishability preservation**
   (`noisy_k_round_indistinguishability`): independent intermediate check-readout flips of rate
   `q ∈ [0, 1/2)` on rounds `1, …, K` with ideal terminal syndrome at round `K + 1` preserve exact
   `K`-round observational indistinguishability for any two fault laws with identical `K`-round
   marginals.
2. **Mandatory readout-error barrier (`Theorem S2(i)`, `muMin_ge_one`)**: on every admissible
   arbitrary-rate CSS code (`d_X = 2m + 1 ≥ 3`, no weight-1 `X`-stabilizers), every weight-`m`
   support matching the witness terminal syndrome lies in class `ℓ(Lbar)` and satisfies
   `μ_min(C, Lbar) ≥ 1`, so every weight-`m` compatible history suffers at least `K · μ_min ≥ K`
   intermediate readout flips (`O(p^m q^{K μ_min})`).
3. **Joint scaling limits & unique crossing (`Theorem S2(ii)`, `noisy_witness_leading_limit`,
   `existsUnique_noisy_crossing`)**: along any sequence `(p_j, q_j) → (0⁺, 0⁺)` with
   `q_j^{K μ_min} / p_j → κ ∈ [0, κ_c)`, `p_j^{-(m+1)} W_0 → N_0 (1 - v)^{m+1}`,
   `p_j^{-(m+1)} W_{ℓ(Lbar)} → N_{ℓ(Lbar)} v (1 - v)^m + κ Q_ro(v)`, and all other classes vanish,
   with a unique crossing `v_*(κ) ∈ (0, v_*]` of strictly positive slope.
4. **Uniform terminal Bayes-risk upper bound & positive relative minimax excess risk
   (`Theorem S2(iii)`, `noisy_terminal_bayesRisk_le_union`, `theorem_S6_noisy_relative_minimax`)**:
   the terminal minimum-weight decoder satisfies `R_h* ≤ C(n, m+1) (K+1)^{m+1} p^{m+1}` uniformly
   for all `q ∈ [0, 1]`, yielding a strictly positive `liminf` relative minimax excess risk.
5. **Joint noise-scaling dichotomy & global disappearance (`Corollary S3`)**:
   - **(i) Universal survival (`corollary_S3_universal_scaling`)**: `q^K = o(p)` (including every
     proportional ray `q = c p`) preserves the ideal threshold `v_*` and positive relative minimax
     excess risk.
   - **(ii) Supercritical witness disappearance (`corollary_S3_supercritical_witness_disappearance`)**:
     `liminf q^{K μ_min} / p > κ_c` eliminates the witness reversal uniformly on `[0, 1 - ε]`.
   - **(iii) Global disappearance at fixed readout noise (`corollary_S3_fixed_q_global_disappearance`)**:
     for every single-logical (`k = 1`) odd-distance CSS code with even-weight `X`-stabilizers and
     fixed `q ∈ (0, 1/2)`, minimum-weight terminal decoding is simultaneously Bayes-optimal under
     both laws across all `2^{r(K+1)}` records for all sufficiently small `p > 0`, making the
     unconditional minimax excess risk vanish identically.
6. **Exact `10 / 71` proportional readout plateau (`rep3_K2_proportional_plateau_10_over_71`)**:
   exact algebraic verification over all `64` noisy records of `rep3CSSCode` (`K = 2`, `v_A = p`,
   `v_B = 3/4`, `q = c p`) proving that for every real `c ≥ 1`, `R_A*/p² → 21`, `R_B*/p² → 27/4`,
   only the `6` ideal witness records reverse, and the limiting relative minimax excess risk equals
   `10 / 71`.
-/

open scoped BigOperators Topology
open Filter

namespace RenewalQEC

section NoisySyndromeSection

variable {n r : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

/-! ### 1. Cumulative syndromes & phenomenological noisy intermediate extraction -/

/-- Cumulative physical `X`-error `E_t = ⨁_{τ ≤ t} z_τ` after round `t`. -/
def cumErr {n T : ℕ} (Z : Fin n → Fin T → Bool) (t : Fin T) : Finset (Fin n) :=
  totalSymmDiff (Finset.univ.filter fun τ : Fin T => τ ≤ t) (roundSupp Z)

lemma cumErr_last {n K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) :
    cumErr Z (Fin.last K) = terminalErr Z := by
  unfold cumErr terminalErr
  congr 1
  ext τ
  simp [Fin.le_last]

/-- Ideal cumulative syndrome record `σ_t = H_Z E_t` across `T` rounds. -/
def cumSyndromeRecord {n r T : ℕ} (C : CSSCode n r) (Z : Fin n → Fin T → Bool) :
    Fin T → Fin r → Bool :=
  fun t => C.syndrome (cumErr Z t)

lemma cumSyndromeRecord_last {K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) :
    cumSyndromeRecord C Z (Fin.last K) = C.syndrome (terminalErr Z) := by
  simp [cumSyndromeRecord, cumErr_last]

/-- Hamming distance `|s₁ ⊕ s₂|` between two `r`-bit syndromes. -/
def flipCount {r : ℕ} (s₁ s₂ : Fin r → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin r => s₁ j ≠ s₂ j).card

lemma flipCount_le {r : ℕ} (s₁ s₂ : Fin r → Bool) : flipCount s₁ s₂ ≤ r := by
  simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin r => s₁ j ≠ s₂ j)

lemma flipCount_eq_zero_iff {r : ℕ} (s₁ s₂ : Fin r → Bool) :
    flipCount s₁ s₂ = 0 ↔ s₁ = s₂ := by
  unfold flipCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext j; by_contra hne; exact h (Finset.mem_univ j) hne
  · intro h j _ hne; exact hne (congrFun h j)

lemma flipCount_pos_iff {r : ℕ} (s₁ s₂ : Fin r → Bool) :
    1 ≤ flipCount s₁ s₂ ↔ s₁ ≠ s₂ := by
  rw [ne_eq, ← flipCount_eq_zero_iff]
  omega

/-- Total intermediate readout flips across rounds `t = 0, …, K - 1`. -/
def interFlipCount {r K : ℕ} (s o : Fin (K + 1) → Fin r → Bool) : ℕ :=
  ∑ t : Fin K, flipCount (s t.castSucc) (o t.castSucc)

lemma interFlipCount_le {r K : ℕ} (s o : Fin (K + 1) → Fin r → Bool) :
    interFlipCount s o ≤ K * r := by
  calc interFlipCount s o
      ≤ ∑ _t : Fin K, r := Finset.sum_le_sum fun t _ => flipCount_le _ _
    _ = K * r := by simp

lemma interFlipCount_eq_zero_iff {r K : ℕ} (s o : Fin (K + 1) → Fin r → Bool) :
    interFlipCount s o = 0 ↔ ∀ t : Fin K, s t.castSucc = o t.castSucc := by
  unfold interFlipCount
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h t; exact (flipCount_eq_zero_iff _ _).mp (h t (Finset.mem_univ t))
  · intro h t _; exact (flipCount_eq_zero_iff _ _).mpr (h t)

/-- Phenomenological intermediate readout channel probability `P(o | s)` with i.i.d. flip rate `q`
on rounds `0, …, K - 1` and ideal terminal syndrome on round `K` (`Fin.last K`). -/
def noisyReadoutProb {r K : ℕ} (q : ℝ) (s o : Fin (K + 1) → Fin r → Bool) : ℝ :=
  if s (Fin.last K) = o (Fin.last K) then
    q ^ interFlipCount s o * (1 - q) ^ (K * r - interFlipCount s o)
  else 0

lemma noisyReadoutProb_nonneg {r K : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s o : Fin (K + 1) → Fin r → Bool) :
    0 ≤ noisyReadoutProb q s o := by
  unfold noisyReadoutProb
  split_ifs
  · exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)
  · exact le_rfl

lemma noisyReadoutProb_le_one {r K : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s o : Fin (K + 1) → Fin r → Bool) :
    noisyReadoutProb q s o ≤ 1 := by
  unfold noisyReadoutProb
  split_ifs
  · have h1 : q ^ interFlipCount s o ≤ 1 := pow_le_one₀ hq0 hq1
    have h2 : (1 - q) ^ (K * r - interFlipCount s o) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
    nlinarith [pow_nonneg hq0 (interFlipCount s o)]
  · exact zero_le_one

/-- Product factorization of the `K`-round intermediate Bernoulli readout kernel. -/
lemma bernoulli_vec_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (s : ι → Bool) :
    ∑ o : ι → Bool,
      q ^ (Finset.univ.filter fun i => s i ≠ o i).card *
      (1 - q) ^ (Fintype.card ι - (Finset.univ.filter fun i => s i ≠ o i).card) = 1 := by
  have hterm : ∀ o : ι → Bool,
      q ^ (Finset.univ.filter fun i => s i ≠ o i).card *
      (1 - q) ^ (Fintype.card ι - (Finset.univ.filter fun i => s i ≠ o i).card) =
      ∏ i : ι, (if s i ≠ o i then q else 1 - q) := by
    intro o
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i => s i ≠ o i)
    simp only [Finset.card_univ] at hadd
    omega
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b => if s i ≠ b then q else 1 - q)]
  refine Finset.prod_eq_one fun i _ => ?_
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  cases s i <;> simp

/-- Normalization: summing `noisyReadoutProb q s o` over all observed `(K + 1)`-round records `o`
equals `1` for every ideal cumulative syndrome `s` and every `q : ℝ`. -/
lemma sum_noisyReadoutProb_eq_one {r K : ℕ} (q : ℝ) (s : Fin (K + 1) → Fin r → Bool) :
    ∑ o : Fin (K + 1) → Fin r → Bool, noisyReadoutProb q s o = 1 := by
  classical
  -- Biject `{o | o (last K) = s (last K)}` with `Fin K × Fin r → Bool`
  let e : (Fin K × Fin r → Bool) ≃ {o : Fin (K + 1) → Fin r → Bool // o (Fin.last K) = s (Fin.last K)} :=
    { toFun := fun f =>
        ⟨fun t j => if h : t.val < K then f (⟨t.val, h⟩, j) else s (Fin.last K) j,
          by funext j; simp⟩
      invFun := fun o p => o.1 p.1.castSucc p.2
      left_inv := fun f => by
        funext ⟨t, j⟩
        simp [t.isLt]
      right_inv := fun ⟨o, ho⟩ => by
        ext t j
        by_cases h : t.val < K
        · simp [h]
        · have ht : t = Fin.last K := Fin.ext (by have := t.isLt; simp only [Fin.val_last]; omega)
          subst ht
          simp [congrFun ho j] }
  have hsum_sub :
      ∑ o : Fin (K + 1) → Fin r → Bool, noisyReadoutProb q s o =
      ∑ o : {o : Fin (K + 1) → Fin r → Bool // o (Fin.last K) = s (Fin.last K)},
        noisyReadoutProb q s o.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun o : Fin (K + 1) → Fin r → Bool =>
        o (Fin.last K) = s (Fin.last K)) (by simp)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold noisyReadoutProb
    by_cases h : o (Fin.last K) = s (Fin.last K)
    · simp [h]
    · have h' : s (Fin.last K) ≠ o (Fin.last K) := Ne.symm h
      simp [h, h']
  rw [hsum_sub, ← Fintype.sum_equiv e (fun f =>
    q ^ (Finset.univ.filter fun p : Fin K × Fin r => s p.1.castSucc p.2 ≠ f p).card *
    (1 - q) ^ (Fintype.card (Fin K × Fin r) -
      (Finset.univ.filter fun p : Fin K × Fin r => s p.1.castSucc p.2 ≠ f p).card))
    (fun o => noisyReadoutProb q s o.1)]
  · exact bernoulli_vec_sum_one q (fun p : Fin K × Fin r => s p.1.castSucc p.2)
  · intro f
    symm
    unfold noisyReadoutProb
    have hlast : s (Fin.last K) = (e f).1 (Fin.last K) := (e f).2.symm
    rw [if_pos hlast]
    have hcard : interFlipCount s (e f).1 =
        (Finset.univ.filter fun p : Fin K × Fin r => s p.1.castSucc p.2 ≠ f p).card := by
      unfold interFlipCount flipCount
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_
      · intro ⟨t, j⟩ ha
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [e, t.isLt] using ha
      · intro ⟨t₁, j₁⟩ _ ⟨t₂, j₂⟩ _ h
        cases h; rfl
      · intro ⟨t, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨t, j⟩, by simpa [e, t.isLt] using hp, rfl⟩
    rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Reference correction `noisyRefCorr C P K y` depending ONLY on the terminal syndrome
`y (Fin.last K)` (so all trajectories sharing `y (Fin.last K)` share the same reference coset). -/
noncomputable def noisyRefCorr (K : ℕ) (y : Fin (K + 1) → Fin r → Bool) : Finset (Fin n) := by
  classical
  exact if y (Fin.last K) = C.syndrome P.R then P.S₁ ∪ P.S₂
    else if h : ∃ e : Finset (Fin n), C.syndrome e = y (Fin.last K) then h.choose else ∅

lemma symmDiff_cancel_right_both {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff (symmDiff A C) (symmDiff B C) = symmDiff A B := by
  ext x; simp only [Finset.mem_symmDiff]; tauto

lemma symmDiff_four {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    symmDiff (symmDiff A B) (symmDiff C D) = symmDiff (symmDiff A C) (symmDiff B D) := by
  ext x; simp only [Finset.mem_symmDiff]; tauto

lemma WitnessPartition_disj_12_R : Disjoint (P.S₁ ∪ P.S₂) P.R :=
  Finset.disjoint_union_left.mpr ⟨P.disj_1R, P.disj_2R⟩

lemma WitnessPartition_symmDiff_12_R : symmDiff (P.S₁ ∪ P.S₂) P.R = C.minLogical := by
  rw [symmDiff_eq_union_of_disjoint (WitnessPartition_disj_12_R C P), P.union_eq]

lemma noisyRefCorr_syndrome_compat {K : ℕ} {e : Finset (Fin n)}
    {y : Fin (K + 1) → Fin r → Bool} (h : C.syndrome e = y (Fin.last K)) :
    C.inKer (symmDiff e (noisyRefCorr C P K y)) := by
  classical
  unfold noisyRefCorr
  rw [← C.syndrome_eq_iff_symmDiff_inKer]
  by_cases hy : y (Fin.last K) = C.syndrome P.R
  · rw [if_pos hy, h, hy]
    symm
    rw [C.syndrome_eq_iff_symmDiff_inKer, WitnessPartition_symmDiff_12_R]
    exact C.minLogical_inKer
  · rw [if_neg hy]
    have hex : ∃ e' : Finset (Fin n), C.syndrome e' = y (Fin.last K) := ⟨e, h⟩
    rw [dif_pos hex, h, hex.choose_spec]

/-- Full `(K + 1)`-round phenomenological noisy joint mass table `W_q(y, ℓ)` over all cumulative
noisy syndrome records `y : Fin (K + 1) → Fin r → Bool` and all `2^k` logical classes `ℓ`. -/
noncomputable def noisyJointMass (K : ℕ) (p v q : ℝ)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
      C.syndrome (terminalErr Z) = y (Fin.last K) ∧
      cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ),
    multiWordProb p (cssDeadTimeRet K v) Z * noisyReadoutProb q (cumSyndromeRecord C Z) y

/-- Full noisy joint mass table induced directly by any stationary `WaitingTimeLaw` `W`. -/
noncomputable def noisyJointMassOfLaw (K : ℕ) (W : WaitingTimeLaw) (q : ℝ)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
      C.syndrome (terminalErr Z) = y (Fin.last K) ∧
      cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ),
    multiWordProb W.rate (returnProb W.pmf) Z * noisyReadoutProb q (cumSyndromeRecord C Z) y

lemma noisyJointMass_nonneg {K : ℕ} (hK : 2 ≤ K) {p v q : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) :
    0 ≤ noisyJointMass C P K p v q y ℓ :=
  Finset.sum_nonneg fun Z _ =>
    mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Z)
      (noisyReadoutProb_nonneg hq0 hq1 _ _)

/-- `K`-round noisy cumulative syndrome marginal distribution `P_W(y_{1:K})` under readout flip rate
`q`. -/
noncomputable def noisyKRoundDistOfLaw (K : ℕ) (W : WaitingTimeLaw) (q : ℝ)
    (yK : Fin K → Fin r → Bool) : ℝ :=
  ∑ Z : Fin n → Fin K → Bool,
    multiWordProb W.rate (returnProb W.pmf) Z *
    q ^ (∑ t : Fin K, flipCount (cumSyndromeRecord C Z t) (yK t)) *
    (1 - q) ^ (K * r - ∑ t : Fin K, flipCount (cumSyndromeRecord C Z t) (yK t))

/-- **Exact `K`-round noisy observational indistinguishability**: any two stationary renewal laws
with identical `K`-round fault distributions induce the exact same `K`-round noisy cumulative
syndrome distribution for every readout error rate `q`. -/
theorem noisy_k_round_indistinguishability {K : ℕ} (WA WB : WaitingTimeLaw) (q : ℝ)
    (hK_eq : ∀ Z : Fin n → Fin K → Bool,
      multiWordProb WA.rate (returnProb WA.pmf) Z =
      multiWordProb WB.rate (returnProb WB.pmf) Z)
    (yK : Fin K → Fin r → Bool) :
    noisyKRoundDistOfLaw C K WA q yK = noisyKRoundDistOfLaw C K WB q yK := by
  unfold noisyKRoundDistOfLaw
  exact Finset.sum_congr rfl fun Z _ => by rw [hK_eq Z]

/-! ### 2. Witness record, mandatory readout-error barrier `μ_min ≥ 1`, and `Q_ro(v)` (Theorem S6(i)) -/

/-- Noisy cumulative witness syndrome record `σ̃* = (s_1, …, s_1, s_tot)` (Eq. (S44)). -/
def noisyWitnessRecord (K : ℕ) : Fin (K + 1) → Fin r → Bool :=
  fun t => if t = Fin.last K then C.syndrome P.R else C.syndrome P.S₁

lemma noisyWitnessRecord_last (K : ℕ) :
    noisyWitnessRecord C P K (Fin.last K) = C.syndrome P.R := by
  simp [noisyWitnessRecord]

lemma noisyRefCorr_witness (K : ℕ) :
    noisyRefCorr C P K (noisyWitnessRecord C P K) = P.S₁ ∪ P.S₂ := by
  classical
  unfold noisyRefCorr
  rw [noisyWitnessRecord_last, if_pos rfl]

/-- Equivalence between cumulative and incremental witness records when readout noise is zero. -/
lemma cumSyndromeRecord_eq_noisyWitness_iff {K : ℕ} (hK : 2 ≤ K)
    (Z : Fin n → Fin (K + 1) → Bool) :
    cumSyndromeRecord C Z = noisyWitnessRecord C P K ↔
      cssSyndromeRecord C Z = witnessRecord P K := by
  have hS12_R : C.syndrome (P.S₁ ∪ P.S₂) = C.syndrome P.R := by
    rw [C.syndrome_eq_iff_symmDiff_inKer, WitnessPartition_symmDiff_12_R]
    exact C.minLogical_inKer
  have hS1_S2 : ∀ j : Fin r,
      xor (C.syndrome P.S₁ j) (C.syndrome P.S₂ j) = C.syndrome P.R j := by
    intro j
    rw [← hS12_R, ← symmDiff_eq_union_of_disjoint P.disj_12, C.syndrome_symmDiff]
  -- Helper: `cumErr Z (t.succ)` vs `cumErr Z t.castSucc`
  have hcum_zero : cumErr Z (0 : Fin (K + 1)) = roundSupp Z 0 := by
    unfold cumErr
    have hf : (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ (0 : Fin (K + 1))) = insert 0 ∅ := by
      ext τ; simp
    rw [hf, totalSymmDiff_insert (Finset.notMem_empty 0), totalSymmDiff_empty, symmDiff_empty_right]
  have hcum_step : ∀ t : Fin K,
      cumErr Z t.succ = symmDiff (roundSupp Z t.succ) (cumErr Z t.castSucc) := by
    intro t
    unfold cumErr
    have hnot : t.succ ∉ Finset.univ.filter (fun τ : Fin (K + 1) => τ ≤ t.castSucc) := by
      simp [Fin.le_iff_val_le_val]
    have hf : (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.succ) =
        insert t.succ (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    rw [hf, totalSymmDiff_insert hnot]
  constructor
  · intro hcum
    funext t j
    have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    by_cases ht0 : t = 0
    · subst ht0
      have h0 := congrFun (congrFun hcum 0) j
      simp only [cumSyndromeRecord, hcum_zero, noisyWitnessRecord, h0ne, ↓reduceIte] at h0
      simp [cssSyndromeRecord, witnessRecord, h0]
    · obtain ⟨t', rfl⟩ := Fin.exists_succ_eq.mpr ht0
      have hstep := congrFun (C.syndrome_symmDiff (roundSupp Z t'.succ) (cumErr Z t'.castSucc)) j
      rw [← hcum_step t'] at hstep
      have hcur : C.syndrome (cumErr Z t'.succ) j = noisyWitnessRecord C P K t'.succ j :=
        congrFun (congrFun hcum t'.succ) j
      have hprev : C.syndrome (cumErr Z t'.castSucc) j = noisyWitnessRecord C P K t'.castSucc j :=
        congrFun (congrFun hcum t'.castSucc) j
      have hprev_ne : t'.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t'
      simp only [noisyWitnessRecord, hprev_ne, ↓reduceIte] at hprev
      by_cases hlast : t'.succ = Fin.last K
      · simp only [noisyWitnessRecord, if_pos hlast] at hcur
        rw [hcur, hprev] at hstep
        have hxor := hS1_S2 j
        simp only [cssSyndromeRecord, witnessRecord, hlast, h0ne.symm, ↓reduceIte]
        cases ha : C.syndrome (roundSupp Z t'.succ) j <;>
          cases hb : C.syndrome P.S₁ j <;>
          cases hc : C.syndrome P.S₂ j <;> simp_all
      · simp only [noisyWitnessRecord, if_neg hlast] at hcur
        rw [hcur, hprev] at hstep
        simp only [cssSyndromeRecord, witnessRecord, ht0, hlast, ↓reduceIte]
        cases ha : C.syndrome (roundSupp Z t'.succ) j <;>
          cases hb : C.syndrome P.S₁ j <;> simp_all
  · intro hinc
    -- Prove by induction on `t.val`
    have hind : ∀ k (hk : k < K + 1),
        cumSyndromeRecord C Z ⟨k, hk⟩ = noisyWitnessRecord C P K ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0eq : (⟨0, hk⟩ : Fin (K + 1)) = 0 := rfl
        have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [h0eq]
        funext j
        have h0 := congrFun (congrFun hinc 0) j
        simp only [cssSyndromeRecord, witnessRecord, ↓reduceIte] at h0
        simp [cumSyndromeRecord, hcum_zero, noisyWitnessRecord, h0ne, h0]
      | succ k' ih =>
        intro hk
        let t' : Fin K := ⟨k', by omega⟩
        have ht_eq : (⟨k' + 1, hk⟩ : Fin (K + 1)) = t'.succ := rfl
        have ht_cast : (⟨k', by omega⟩ : Fin (K + 1)) = t'.castSucc := rfl
        have hprev := ih (by omega)
        rw [ht_cast] at hprev
        have hprev_ne : t'.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t'
        have hprev_s1 : C.syndrome (cumErr Z t'.castSucc) = C.syndrome P.S₁ := by
          simpa [cumSyndromeRecord, noisyWitnessRecord, hprev_ne] using hprev
        rw [ht_eq]
        funext j
        simp only [cumSyndromeRecord, hcum_step t', C.syndrome_symmDiff, hprev_s1]
        have hcur := congrFun (congrFun hinc t'.succ) j
        have ht0 : t'.succ ≠ 0 := Fin.succ_ne_zero t'
        by_cases hlast : t'.succ = Fin.last K
        · simp only [cssSyndromeRecord, witnessRecord, if_neg ht0, if_pos hlast] at hcur
          simp only [noisyWitnessRecord, if_pos hlast, hcur]
          rw [Bool.xor_comm, hS1_S2 j]
        · simp only [cssSyndromeRecord, witnessRecord, if_neg ht0, if_neg hlast] at hcur
          simp only [noisyWitnessRecord, if_neg hlast, hcur, Bool.false_xor]
    funext ⟨k, hk⟩
    exact hind k hk

/-- Nonempty set `U_m = {U ⊆ Fin n : |U| = m, H_Z e_U = s_tot}` of weight-`m` terminal error
patterns matching `s_tot = H_Z e_R`. -/
def weightMSupports : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun U : Finset (Fin n) => U.card = C.halfDist ∧ C.syndrome U = C.syndrome P.R

lemma R_mem_weightMSupports : P.R ∈ weightMSupports C P := by
  simp [weightMSupports, P.card_R]

lemma weightMSupports_nonempty : (weightMSupports C P).Nonempty :=
  ⟨P.R, R_mem_weightMSupports C P⟩

/-- Every terminal support matching `s_tot` has Hamming weight at least `m`; if it lies in class `0`
relative to `S₁ ∪ S₂`, its weight is at least `m + 1`. -/
lemma card_ge_halfDist_of_syndrome_R {E : Finset (Fin n)} (hE : C.syndrome E = C.syndrome P.R) :
    C.halfDist ≤ E.card := by
  have hker : C.inKer (symmDiff E (P.S₁ ∪ P.S₂)) := by
    rw [← C.syndrome_eq_iff_symmDiff_inKer, hE]
    symm
    rw [C.syndrome_eq_iff_symmDiff_inKer, WitnessPartition_symmDiff_12_R]
    exact C.minLogical_inKer
  by_cases h0 : symmDiff E (P.S₁ ∪ P.S₂) ∈ C.stabX
  · -- Class 0: `E ∆ R = (E ∆ (S1 ∪ S2)) ∆ Lbar ∈ ker \ stabX`
    have hER_ker : C.inKer (symmDiff E P.R) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp hE
    have hER_not : symmDiff E P.R ∉ C.stabX := by
      intro hmem
      have hL := WitnessPartition_symmDiff_12_R C P
      have hcomb : symmDiff (symmDiff E (P.S₁ ∪ P.S₂)) (symmDiff E P.R) = C.minLogical := by
        rw [← hL]
        ext x; simp only [Finset.mem_symmDiff]; tauto
      have : C.minLogical ∈ C.stabX := by
        rw [← hcomb]; exact C.symmDiff_mem_stabX _ h0 _ hmem
      exact C.minLogical_not_mem_stabX this
    have hd := C.dist_le (symmDiff E P.R) hER_ker hER_not
    have hle := card_symmDiff_le_add E P.R
    rw [P.card_R] at hle
    omega
  · have hd := C.dist_le (symmDiff E (P.S₁ ∪ P.S₂)) hker h0
    have hle := card_symmDiff_le_add E (P.S₁ ∪ P.S₂)
    have h12 : (P.S₁ ∪ P.S₂).card = C.halfDist + 1 := by
      rw [Finset.card_union_of_disjoint P.disj_12, P.card_S₁, P.card_S₂]
    omega

/-- **Theorem S6(i), logical class of `U_m`**: every weight-`m` support `U ∈ U_m` lies in logical
class `ℓ(Lbar)` relative to `S₁ ∪ S₂`. -/
theorem weightMSupports_class_barL {U : Finset (Fin n)} (hU : U ∈ weightMSupports C P) :
    ∃ hker : C.inKer (symmDiff U (P.S₁ ∪ P.S₂)), C.classOf _ hker = C.barLClass := by
  have hUcard : U.card = C.halfDist := (Finset.mem_filter.mp hU).2.1
  have hUsyn : C.syndrome U = C.syndrome P.R := (Finset.mem_filter.mp hU).2.2
  have hUR_ker : C.inKer (symmDiff U P.R) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp hUsyn
  have hUR_lt : (symmDiff U P.R).card < 2 * C.halfDist + 1 := by
    have hle := card_symmDiff_le_add U P.R
    rw [hUcard, P.card_R] at hle
    omega
  have hUR_stab : symmDiff U P.R ∈ C.stabX := C.mem_stabX_of_inKer_of_card_lt hUR_ker hUR_lt
  have hL := WitnessPartition_symmDiff_12_R C P
  have hker : C.inKer (symmDiff U (P.S₁ ∪ P.S₂)) := by
    have heq : symmDiff U (P.S₁ ∪ P.S₂) = symmDiff (symmDiff U P.R) C.minLogical := by
      rw [← hL]; ext x; simp only [Finset.mem_symmDiff]; tauto
    rw [heq]
    exact C.inKer_symmDiff hUR_ker C.minLogical_inKer
  refine ⟨hker, ?_⟩
  rw [CSSCode.barLClass, C.classOf_eq_iff]
  have heq : symmDiff (symmDiff U (P.S₁ ∪ P.S₂)) C.minLogical = symmDiff U P.R := by
    rw [← hL]; ext x; simp only [Finset.mem_symmDiff]; tauto
  rw [heq]
  exact hUR_stab

/-- **Theorem S6(i), core barrier lemma**: no subset `E ⊆ U` of any weight-`m` support `U ∈ U_m`
can reproduce the intermediate witness syndrome `s₁ = H_Z e_{S₁}`. -/
theorem syndrome_ne_S1_of_subset_weightM {U : Finset (Fin n)} (hU : U ∈ weightMSupports C P)
    {E : Finset (Fin n)} (hEU : E ⊆ U) :
    C.syndrome E ≠ C.syndrome P.S₁ := by
  intro heq
  have hUcard : U.card = C.halfDist := (Finset.mem_filter.mp hU).2.1
  have hEcard : E.card ≤ C.halfDist := hUcard ▸ Finset.card_le_card hEU
  have hg_ker : C.inKer (symmDiff E P.S₁) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp heq
  have hg_lt : (symmDiff E P.S₁).card < 2 * C.halfDist + 1 := by
    have hle := card_symmDiff_le_add E P.S₁
    rw [P.card_S₁] at hle
    omega
  have hg_stab : symmDiff E P.S₁ ∈ C.stabX := C.mem_stabX_of_inKer_of_card_lt hg_ker hg_lt
  -- `E` must be nonempty, else `P.S₁ ∈ stabX` gives logical `P.S₂ ∪ P.R` of weight `m + 1 < 2m + 1`
  have hE_pos : 1 ≤ E.card := by
    by_contra h0
    have hE_emp : E = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hE_emp, symmDiff_empty_left] at hg_stab
    have hL' : symmDiff C.minLogical P.S₁ = P.S₂ ∪ P.R := by
      have hdisj : Disjoint P.S₁ (P.S₂ ∪ P.R) :=
        Finset.disjoint_union_right.mpr ⟨P.disj_12, P.disj_1R⟩
      rw [← P.union_eq, Finset.union_assoc, ← symmDiff_eq_union_of_disjoint hdisj]
      ext x; simp only [Finset.mem_symmDiff]; tauto
    have hker' : C.inKer (P.S₂ ∪ P.R) := by
      rw [← hL']; exact C.inKer_symmDiff C.minLogical_inKer (C.stabX_subset_ker _ hg_stab)
    have hnot' : P.S₂ ∪ P.R ∉ C.stabX := by
      intro hmem
      have hcomb : symmDiff (P.S₂ ∪ P.R) P.S₁ = C.minLogical := by
        rw [← hL']; ext x; simp only [Finset.mem_symmDiff]; tauto
      exact C.minLogical_not_mem_stabX (hcomb ▸ C.symmDiff_mem_stabX _ hmem _ hg_stab)
    have hd := C.dist_le (P.S₂ ∪ P.R) hker' hnot'
    have hcard' : (P.S₂ ∪ P.R).card ≤ 1 + C.halfDist := by
      calc (P.S₂ ∪ P.R).card ≤ P.S₂.card + P.R.card := Finset.card_union_le _ _
        _ = 1 + C.halfDist := by rw [P.card_S₂, P.card_R]
    have hm := C.halfDist_pos
    omega
  -- Now `h := (U \ E) ∆ S₂ ∈ ker H_Z` has weight `≤ (m - 1) + 1 = m < 2m + 1`, so `h ∈ stabX`
  obtain ⟨hUker, hUbarL⟩ := weightMSupports_class_barL C P hU
  have hdecomp : symmDiff (symmDiff E P.S₁) (symmDiff (U \ E) P.S₂) = symmDiff U (P.S₁ ∪ P.S₂) := by
    have hEU_eq : symmDiff E (U \ E) = U := by
      rw [symmDiff_eq_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hEU]
    have h12_eq : symmDiff P.S₁ P.S₂ = P.S₁ ∪ P.S₂ := symmDiff_eq_union_of_disjoint P.disj_12
    rw [symmDiff_four, hEU_eq, h12_eq]
  have hh_ker : C.inKer (symmDiff (U \ E) P.S₂) := by
    have heq2 : symmDiff (U \ E) P.S₂ = symmDiff (symmDiff E P.S₁) (symmDiff U (P.S₁ ∪ P.S₂)) := by
      rw [← hdecomp, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
    rw [heq2]
    exact C.inKer_symmDiff hg_ker hUker
  have hh_lt : (symmDiff (U \ E) P.S₂).card < 2 * C.halfDist + 1 := by
    have hle := card_symmDiff_le_add (U \ E) P.S₂
    have hsdiff : (U \ E).card = C.halfDist - E.card := by
      rw [Finset.card_sdiff_of_subset hEU, hUcard]
    rw [hsdiff, P.card_S₂] at hle
    have hm := C.halfDist_pos
    omega
  have hh_stab : symmDiff (U \ E) P.S₂ ∈ C.stabX := C.mem_stabX_of_inKer_of_card_lt hh_ker hh_lt
  have hU_stab : symmDiff U (P.S₁ ∪ P.S₂) ∈ C.stabX :=
    hdecomp ▸ C.symmDiff_mem_stabX _ hg_stab _ hh_stab
  have hzero : C.classOf _ hUker = C.zeroClass := (C.classOf_eq_zeroClass_iff hUker).mpr hU_stab
  exact C.barLClass_ne_zeroClass (hUbarL.symm.trans hzero)

/-- Pairs `(U, E)` with `U ∈ U_m` and `E ⊆ U`. -/
def weightMSubsets : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (weightMSupports C P).biUnion fun U => U.powerset.map ⟨fun E => (U, E), fun _ _ h => (Prod.mk.inj h).2⟩

lemma weightMSubsets_nonempty : (weightMSubsets C P).Nonempty := by
  refine ⟨(P.R, ∅), ?_⟩
  simp [weightMSubsets, R_mem_weightMSupports]

/-- **Minimum per-round intermediate syndrome discrepancy `μ_min(C, Lbar)`** (Eq. (S45)). -/
def muMin : ℕ :=
  (weightMSubsets C P).inf' (weightMSubsets_nonempty C P)
    fun p => flipCount (C.syndrome p.2) (C.syndrome P.S₁)

/-- **Theorem S6(i)**: `μ_min(C, Lbar) ≥ 1` for every admissible CSS code and witness partition. -/
theorem muMin_ge_one : 1 ≤ muMin C P := by
  unfold muMin
  rw [Finset.le_inf'_iff]
  rintro ⟨U, E⟩ hmem
  simp only [weightMSubsets, Finset.mem_biUnion, Finset.mem_map, Finset.mem_powerset,
    Function.Embedding.coeFn_mk] at hmem
  rcases hmem with ⟨U', hU', E', hE'U', hEq⟩
  cases hEq
  exact (flipCount_pos_iff _ _).mpr (syndrome_ne_S1_of_subset_weightM C P hU' hE'U')

lemma muMin_le_flipCount {U E : Finset (Fin n)} (hU : U ∈ weightMSupports C P) (hEU : E ⊆ U) :
    muMin C P ≤ flipCount (C.syndrome E) (C.syndrome P.S₁) := by
  unfold muMin
  exact Finset.inf'_le (f := fun p : Finset (Fin n) × Finset (Fin n) =>
    flipCount (C.syndrome p.2) (C.syndrome P.S₁)) (b := (U, E)) (by
      simp only [weightMSubsets, Finset.mem_biUnion, Finset.mem_map, Finset.mem_powerset,
        Function.Embedding.coeFn_mk]
      exact ⟨U, hU, E, hEU, rfl⟩)

lemma exists_attaining_muMin :
    ∃ U ∈ weightMSupports C P, ∃ E ⊆ U, flipCount (C.syndrome E) (C.syndrome P.S₁) = muMin C P := by
  obtain ⟨⟨U, E⟩, hmem, hmin⟩ :=
    Finset.exists_mem_eq_inf' (weightMSubsets_nonempty C P)
      (fun p : Finset (Fin n) × Finset (Fin n) => flipCount (C.syndrome p.2) (C.syndrome P.S₁))
  simp only [weightMSubsets, Finset.mem_biUnion, Finset.mem_map, Finset.mem_powerset,
    Function.Embedding.coeFn_mk] at hmem
  rcases hmem with ⟨U', hU', E', hE'U', hEq⟩
  have h1 : U' = U := congrArg Prod.fst hEq
  have h2 : E' = E := congrArg Prod.snd hEq
  subst h1; subst h2
  exact ⟨U', hU', E', hE'U', hmin.symm⟩

/-- Every dead-time admissible trajectory `Z` has `terminalErr Z ⊆ trajSupport Z`, and in fact
`(terminalErr Z).card ≤ trajWeight Z`. -/
lemma card_terminalErr_le_trajWeight {K : ℕ} (hK : 2 ≤ K) {Z : Fin n → Fin (K + 1) → Bool}
    (hadm : isCSSDeadTimeTraj Z) :
    (terminalErr Z).card ≤ trajWeight Z := by
  obtain ⟨hdisj_AB, hdisj_int, _, _⟩ := multiWordProb_cssDeadTime_exact hK 0 0 hadm
  have hsub : terminalErr Z ⊆
      (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)) ∪ (interiorRounds K).biUnion (roundSupp Z) := by
    intro q hq
    simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp Z t).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      simp [hem] at hq
    rcases hne with ⟨t, ht⟩
    have hqt : q ∈ roundSupp Z t := (Finset.mem_filter.mp ht).2
    by_cases ht0 : t = 0
    · subst ht0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqt)
    · by_cases htL : t = Fin.last K
      · subst htL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqt)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, by simp [interiorRounds, ht0, htL], hqt⟩)
  calc (terminalErr Z).card
      ≤ ((roundSupp Z 0 ∪ roundSupp Z (Fin.last K)) ∪ (interiorRounds K).biUnion (roundSupp Z)).card :=
        Finset.card_le_card hsub
    _ ≤ (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card +
        ((interiorRounds K).biUnion (roundSupp Z)).card := Finset.card_union_le _ _
    _ = trajWeight Z := by
        unfold trajWeight
        rw [Finset.card_biUnion fun t₁ ht₁ t₂ ht₂ hne => hdisj_int t₁ ht₁ t₂ ht₂ hne]

/-- Every dead-time trajectory `Z` of weight `m` matching `s_tot` has every faulted qubit faulting
exactly once (zero recurrences `A ∩ B = ∅`), monotone `cumErr Z t ⊆ terminalErr Z ∈ U_m`, logical
class `ℓ(Lbar)`, and at least `K * μ_min` intermediate readout flips. -/
lemma weightM_traj_structure {K : ℕ} (hK : 2 ≤ K) {Z : Fin n → Fin (K + 1) → Bool}
    (hadm : isCSSDeadTimeTraj Z) (hw : trajWeight Z = C.halfDist)
    (hsyn : C.syndrome (terminalErr Z) = C.syndrome P.R) :
    terminalErr Z ∈ weightMSupports C P ∧
    roundSupp Z 0 ∩ roundSupp Z (Fin.last K) = ∅ ∧
    (∀ t : Fin (K + 1), cumErr Z t ⊆ terminalErr Z) ∧
    cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) Z = some C.barLClass ∧
    K * muMin C P ≤ interFlipCount (cumSyndromeRecord C Z) (noisyWitnessRecord C P K) := by
  have hge := card_ge_halfDist_of_syndrome_R C P hsyn
  have hle := card_terminalErr_le_trajWeight hK hadm
  have hcard_eq : (terminalErr Z).card = C.halfDist := by omega
  have hUmem : terminalErr Z ∈ weightMSupports C P := by
    simp [weightMSupports, hcard_eq, hsyn]
  -- Every qubit in `A ∪ B ∪ intSet` must belong to `terminalErr Z`, so `A ∩ B = ∅`
  obtain ⟨hdisj_AB, hdisj_int, _, _⟩ := multiWordProb_cssDeadTime_exact hK 0 0 hadm
  set S_all := (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)) ∪ (interiorRounds K).biUnion (roundSupp Z)
  have hsub_all : terminalErr Z ⊆ S_all := by
    intro q hq
    simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp Z t).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hq
    rcases hne with ⟨t, ht⟩
    have hqt : q ∈ roundSupp Z t := (Finset.mem_filter.mp ht).2
    by_cases ht0 : t = 0
    · subst ht0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqt)
    · by_cases htL : t = Fin.last K
      · subst htL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqt)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, by simp [interiorRounds, ht0, htL], hqt⟩)
  have hdisj_U : Disjoint (roundSupp Z 0 ∪ roundSupp Z (Fin.last K))
      ((interiorRounds K).biUnion (roundSupp Z)) := by
    rw [Finset.disjoint_biUnion_right]; exact hdisj_AB
  have hcard_all : S_all.card = C.halfDist := by
    rw [Finset.card_union_of_disjoint hdisj_U,
      Finset.card_biUnion fun t₁ ht₁ t₂ ht₂ hne => hdisj_int t₁ ht₁ t₂ ht₂ hne]
    exact hw
  have heq_all : terminalErr Z = S_all := Finset.eq_of_subset_of_card_le hsub_all (by omega)
  have hinter_emp : roundSupp Z 0 ∩ roundSupp Z (Fin.last K) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have hq0 : q ∈ roundSupp Z 0 := (Finset.mem_inter.mp hq).1
    have hqL : q ∈ roundSupp Z (Fin.last K) := (Finset.mem_inter.mp hq).2
    have hq_mem : q ∈ terminalErr Z := heq_all ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hq0)
    -- Dead-time word has `wordSupport (Z q) = {0, last K}`, even cardinality 2, contradicting `q ∈ terminalErr Z`
    have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hws : wordSupport (Z q) = {0, Fin.last K} := by
      rcases hadm q with h0 | h1 | hbd
      · have : (0 : Fin (K + 1)) ∈ wordSupport (Z q) := by simpa [wordSupport, roundSupp] using hq0
        rw [h0] at this; simp at this
      · have h0m : (0 : Fin (K + 1)) ∈ wordSupport (Z q) := by simpa [wordSupport, roundSupp] using hq0
        have hLm : Fin.last K ∈ wordSupport (Z q) := by simpa [wordSupport, roundSupp] using hqL
        rcases Finset.card_eq_one.mp h1 with ⟨s, hs⟩
        rw [hs] at h0m hLm
        exact absurd ((Finset.mem_singleton.mp h0m).trans (Finset.mem_singleton.mp hLm).symm) h0ne
      · exact hbd
    have hfilt : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp Z t) = wordSupport (Z q) := by
      ext t; simp [wordSupport, roundSupp]
    simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, hfilt,
      hws, Finset.card_pair h0ne] at hq_mem
    omega
  have hcum_sub : ∀ t : Fin (K + 1), cumErr Z t ⊆ terminalErr Z := by
    intro t q hq
    simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t).filter fun τ => q ∈ roundSupp Z τ).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hq
    rcases hne with ⟨τ, hτ⟩
    have hqτ : q ∈ roundSupp Z τ := (Finset.mem_filter.mp hτ).2
    rw [heq_all]
    by_cases hτ0 : τ = 0
    · subst hτ0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hqτ)
    · by_cases hτL : τ = Fin.last K
      · subst hτL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hqτ)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨τ, by simp [interiorRounds, hτ0, hτL], hqτ⟩)
  have hcls : cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) Z = some C.barLClass := by
    rw [noisyRefCorr_witness]
    obtain ⟨hker, hbar⟩ := weightMSupports_class_barL C P hUmem
    unfold cssTrajClass
    rw [dif_pos hker, hbar]
  have hflips : K * muMin C P ≤ interFlipCount (cumSyndromeRecord C Z) (noisyWitnessRecord C P K) := by
    calc K * muMin C P
        = ∑ _t : Fin K, muMin C P := by simp
      _ ≤ ∑ t : Fin K, flipCount (cumSyndromeRecord C Z t.castSucc)
            (noisyWitnessRecord C P K t.castSucc) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
          simp only [cumSyndromeRecord, noisyWitnessRecord, hne, ↓reduceIte]
          exact muMin_le_flipCount C P hUmem (hcum_sub t.castSucc)
  exact ⟨hUmem, hinter_emp, hcum_sub, hcls, hflips⟩

/-- Finite set of dead-time weight-`m` trajectories matching `s_tot` that attain the exact minimum
readout-flip cost `K · μ_min`. -/
def weightMMinChains (K : ℕ) : Finset (Fin n → Fin (K + 1) → Bool) :=
  Finset.univ.filter fun Z =>
    isCSSDeadTimeTraj Z ∧ trajWeight Z = C.halfDist ∧
    C.syndrome (terminalErr Z) = C.syndrome P.R ∧
    interFlipCount (cumSyndromeRecord C Z) (noisyWitnessRecord C P K) = K * muMin C P

/-- Boundary-fault count `n_bd(Z) = |z_1| + |z_{K+1}|` for a weight-`m` trajectory `Z`. -/
def bdCount {K : ℕ} (Z : Fin n → Fin (K + 1) → Bool) : ℕ :=
  (roundSupp Z 0).card + (roundSupp Z (Fin.last K)).card

lemma bdCount_le_halfDist {K : ℕ} {Z : Fin n → Fin (K + 1) → Bool}
    (hmem : Z ∈ weightMMinChains C P K) (hK : 2 ≤ K) :
    bdCount Z ≤ C.halfDist := by
  have hadm := (Finset.mem_filter.mp hmem).2.1
  have hw := (Finset.mem_filter.mp hmem).2.2.1
  have hsyn := (Finset.mem_filter.mp hmem).2.2.2.1
  have hinter := (weightM_traj_structure C P hK hadm hw hsyn).2.1
  have hdisj : Disjoint (roundSupp Z 0) (roundSupp Z (Fin.last K)) :=
    Finset.disjoint_iff_inter_eq_empty.mpr hinter
  have hu : (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card = bdCount Z :=
    Finset.card_union_of_disjoint hdisj
  unfold trajWeight at hw
  omega

/-- The nonnegative readout-assisted polynomial `Q_ro(v)` (Eq. (S46)). -/
def Q_ro (K : ℕ) (v : ℝ) : ℝ :=
  ∑ Z ∈ weightMMinChains C P K, (1 - v) ^ bdCount Z

/-- Critical joint-scaling threshold `κ_c(C, Lbar, K) = N_0 / Q_ro(0)` (Eq. (S46)). -/
noncomputable def kappaCrit (K : ℕ) : ℝ :=
  (cssMult C P C.zeroClass : ℝ) / Q_ro C P K 0

lemma Q_ro_zero_eq_card (K : ℕ) :
    Q_ro C P K 0 = ((weightMMinChains C P K).card : ℝ) := by
  simp [Q_ro]

/-- `Q_ro(0) ≥ 1`: every pair `(U*, E*)` attaining `μ_min` yields a constant chain in
`weightMMinChains`. -/
theorem Q_ro_zero_pos {K : ℕ} (hK : 2 ≤ K) : 0 < Q_ro C P K 0 := by
  rw [Q_ro_zero_eq_card]
  obtain ⟨U, hU, E, hEU, hmin⟩ := exists_attaining_muMin C P
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  let Z0 : Fin n → Fin (K + 1) → Bool := fun q t =>
    if t = 0 then decide (q ∈ E) else if t = Fin.last K then decide (q ∈ U \ E) else false
  have hZ0_mem : Z0 ∈ weightMMinChains C P K := by
    have hr0 : roundSupp Z0 0 = E := by ext q; simp [roundSupp, Z0]
    have hrL : roundSupp Z0 (Fin.last K) = U \ E := by
      ext q; simp [roundSupp, Z0, h0ne.symm]
    have hrInt : ∀ t ∈ interiorRounds K, roundSupp Z0 t = ∅ := by
      intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
      have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
      ext q; simp [roundSupp, Z0, ht0, htL]
    have hadm : isCSSDeadTimeTraj Z0 := by
      intro q
      by_cases hqE : q ∈ E
      · refine Or.inr (Or.inl ?_)
        have hws : wordSupport (Z0 q) = {0} := by
          ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Z0]
          by_cases ht0 : t = 0
          · simp [ht0, hqE]
          · by_cases htL : t = Fin.last K
            · simp [htL, hqE]
            · simp [ht0, htL]
        rw [hws, Finset.card_singleton]
      · by_cases hqU : q ∈ U
        · refine Or.inr (Or.inl ?_)
          have hws : wordSupport (Z0 q) = {Fin.last K} := by
            ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Z0]
            by_cases ht0 : t = 0
            · simp [ht0, hqE, h0ne]
            · by_cases htL : t = Fin.last K
              · simp [htL, hqE, hqU]; omega
              · simp [ht0, htL]
          rw [hws, Finset.card_singleton]
        · refine Or.inl ?_
          ext t; simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, Z0]
          by_cases ht0 : t = 0
          · simp [ht0, hqE]
          · by_cases htL : t = Fin.last K
            · simp [htL, hqU]; intro _; exact hqE
            · simp [ht0, htL]
    have hw : trajWeight Z0 = C.halfDist := by
      unfold trajWeight
      rw [hr0, hrL, Finset.union_sdiff_of_subset hEU]
      have hint0 : ∑ t ∈ interiorRounds K, (roundSupp Z0 t).card = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [hrInt t ht]
      rw [hint0, add_zero]
      exact (Finset.mem_filter.mp hU).2.1
    have hterm : terminalErr Z0 = U := by
      ext q
      simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hf : (Finset.univ.filter fun t : Fin (K + 1) => q ∈ roundSupp Z0 t) =
          (if q ∈ E then {0} else ∅) ∪ (if q ∈ U \ E then {Fin.last K} else ∅) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, roundSupp, Z0]
        by_cases ht0 : t = 0
        · subst ht0
          by_cases hqE : q ∈ E <;> by_cases hqU : q ∈ U <;> simp [hqE, hqU, h0ne]
        · by_cases htL : t = Fin.last K
          · subst htL
            by_cases hqE : q ∈ E <;> by_cases hqU : q ∈ U <;> simp [hqE, hqU, h0ne.symm]
          · by_cases hqE : q ∈ E <;> by_cases hqU : q ∈ U <;> simp [hqE, hqU, ht0, htL]
      rw [hf]
      by_cases hqE : q ∈ E
      · have hqU : q ∈ U := hEU hqE
        simp [hqE, hqU]
      · by_cases hqU : q ∈ U
        · simp [hqE, hqU]
        · simp [hqE, hqU]
    have hsyn : C.syndrome (terminalErr Z0) = C.syndrome P.R := by
      rw [hterm]; exact (Finset.mem_filter.mp hU).2.2
    have hcum : ∀ t : Fin K, cumErr Z0 t.castSucc = E := by
      intro t
      ext q
      simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfilt : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
          fun τ => q ∈ roundSupp Z0 τ) = if q ∈ E then {0} else ∅ := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, roundSupp, Z0]
        by_cases hτ0 : τ = 0
        · subst hτ0
          by_cases hqE : q ∈ E <;> simp [hqE]
        · have hneL : τ ≤ t.castSucc → τ ≠ Fin.last K := by
            intro hle hL; rw [hL] at hle
            have := Fin.le_iff_val_le_val.mp hle
            simp only [Fin.val_last, Fin.val_castSucc] at this
            omega
          by_cases hle : τ ≤ t.castSucc
          · by_cases hqE : q ∈ E <;> simp [hτ0, hle, hneL hle, hqE]
          · by_cases hqE : q ∈ E <;> simp [hτ0, hle, hqE]
      rw [hfilt]
      by_cases hqE : q ∈ E <;> simp [hqE]
    have hflips : interFlipCount (cumSyndromeRecord C Z0) (noisyWitnessRecord C P K) = K * muMin C P := by
      unfold interFlipCount
      have hterm_eq : ∀ t : Fin K,
          flipCount (cumSyndromeRecord C Z0 t.castSucc) (noisyWitnessRecord C P K t.castSucc) = muMin C P := by
        intro t
        have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
        simp only [cumSyndromeRecord, hcum t, noisyWitnessRecord, hne, ↓reduceIte, hmin]
      simp [hterm_eq]
    simp only [weightMMinChains, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hadm, hw, hsyn, hflips⟩
  have hpos : 0 < (weightMMinChains C P K).card := Finset.card_pos.mpr ⟨Z0, hZ0_mem⟩
  exact_mod_cast hpos

lemma kappaCrit_pos {K : ℕ} (hK : 2 ≤ K) : 0 < kappaCrit C P K := by
  unfold kappaCrit
  have hN0 : (0 : ℝ) < (cssMult C P C.zeroClass : ℝ) := by
    exact_mod_cast (cssMult_zero_pos C P)
  exact div_pos hN0 (Q_ro_zero_pos C P hK)

lemma Q_ro_nonneg (K : ℕ) {v : ℝ} (hv1 : v ≤ 1) : 0 ≤ Q_ro C P K v :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hv1) _

lemma Q_ro_ge_Q_ro_zero_mul {K : ℕ} (hK : 2 ≤ K) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Q_ro C P K 0 * (1 - v) ^ (C.halfDist + 1) ≤ Q_ro C P K v := by
  rw [Q_ro_zero_eq_card, Q_ro]
  have hconst : ((weightMMinChains C P K).card : ℝ) * (1 - v) ^ (C.halfDist + 1) =
      ∑ _Z ∈ weightMMinChains C P K, (1 - v) ^ (C.halfDist + 1) := by
    simp
  rw [hconst]
  refine Finset.sum_le_sum fun Z hZ => ?_
  have hbd : bdCount Z ≤ C.halfDist + 1 := Nat.le_succ_of_le (bdCount_le_halfDist C P hZ hK)
  exact pow_le_pow_of_le_one (sub_nonneg.mpr hv1) (by linarith) hbd

/-! ### 3. Unique noisy crossing `v_*(κ) ∈ (0, v_*]` (Theorem S6(ii)) -/

/-- Limiting noisy witness margin `F_κ(v) = N_L v (1 - v)^m + κ Q_ro(v) - N_0 (1 - v)^{m+1}`. -/
def noisyLimitingMargin (K : ℕ) (κ v : ℝ) : ℝ :=
  (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist +
    κ * Q_ro C P K v -
    (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)

/-- Rescaled margin `g_κ(v) = F_κ(v) / (1 - v)^m` on `[0, 1)`, strictly increasing on `[0, 1)`. -/
noncomputable def noisyScaledMargin (K : ℕ) (κ v : ℝ) : ℝ :=
  ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * v -
    (cssMult C P C.zeroClass : ℝ) +
    κ * ∑ Z ∈ weightMMinChains C P K, ((1 - v) ^ (C.halfDist - bdCount Z))⁻¹

lemma noisyLimitingMargin_eq_mul_scaled {K : ℕ} (hK : 2 ≤ K) (κ : ℝ) {v : ℝ} (hv1 : v < 1) :
    noisyLimitingMargin C P K κ v = (1 - v) ^ C.halfDist * noisyScaledMargin C P K κ v := by
  have h1mv_pos : 0 < 1 - v := sub_pos.mpr hv1
  have h1mv_ne : (1 - v) ≠ 0 := ne_of_gt h1mv_pos
  unfold noisyLimitingMargin noisyScaledMargin Q_ro
  have hsum :
      (1 - v) ^ C.halfDist *
        ∑ Z ∈ weightMMinChains C P K, ((1 - v) ^ (C.halfDist - bdCount Z))⁻¹ =
      ∑ Z ∈ weightMMinChains C P K, (1 - v) ^ bdCount Z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hbd : bdCount Z ≤ C.halfDist := bdCount_le_halfDist C P hZ hK
    have hsplit : (1 - v) ^ C.halfDist = (1 - v) ^ bdCount Z * (1 - v) ^ (C.halfDist - bdCount Z) := by
      rw [← pow_add, Nat.add_sub_of_le hbd]
    have hpow_ne : (1 - v) ^ (C.halfDist - bdCount Z) ≠ 0 := pow_ne_zero _ h1mv_ne
    rw [hsplit]
    field_simp [hpow_ne]
  have h1 : (1 - v) ^ C.halfDist *
      (((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * v -
        (cssMult C P C.zeroClass : ℝ)) =
      (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist -
        (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) := by
    rw [pow_succ]; ring
  calc (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist +
        κ * ∑ Z ∈ weightMMinChains C P K, (1 - v) ^ bdCount Z -
        (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
      = ((cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist -
          (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)) +
        κ * ((1 - v) ^ C.halfDist *
          ∑ Z ∈ weightMMinChains C P K, ((1 - v) ^ (C.halfDist - bdCount Z))⁻¹) := by
        rw [hsum]; ring
    _ = (1 - v) ^ C.halfDist *
        (((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * v -
          (cssMult C P C.zeroClass : ℝ) +
          κ * ∑ Z ∈ weightMMinChains C P K, ((1 - v) ^ (C.halfDist - bdCount Z))⁻¹) := by
        rw [← h1]; ring

lemma noisyScaledMargin_strictMono {K : ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ) :
    StrictMonoOn (noisyScaledMargin C P K κ) (Set.Ico 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hN_pos : (0 : ℝ) < (cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ) := by
    have h0 : (0 : ℝ) < (cssMult C P C.zeroClass : ℝ) := by exact_mod_cast cssMult_zero_pos C P
    have h1 : (0 : ℝ) < (cssMult C P C.barLClass : ℝ) := by exact_mod_cast cssMult_barL_pos C P
    linarith
  have hlin :
      ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * v₁ -
        (cssMult C P C.zeroClass : ℝ) <
      ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) * v₂ -
        (cssMult C P C.zeroClass : ℝ) := by
    nlinarith
  have hsum_le :
      ∑ Z ∈ weightMMinChains C P K, ((1 - v₁) ^ (C.halfDist - bdCount Z))⁻¹ ≤
      ∑ Z ∈ weightMMinChains C P K, ((1 - v₂) ^ (C.halfDist - bdCount Z))⁻¹ := by
    refine Finset.sum_le_sum fun Z _ => ?_
    have h1 : 0 < 1 - v₂ := sub_pos.mpr hv₂.2
    have h2 : 1 - v₂ ≤ 1 - v₁ := by linarith
    have hp1 : 0 < (1 - v₂) ^ (C.halfDist - bdCount Z) := pow_pos h1 _
    have hp2 : (1 - v₂) ^ (C.halfDist - bdCount Z) ≤ (1 - v₁) ^ (C.halfDist - bdCount Z) :=
      pow_le_pow_left₀ (le_of_lt h1) h2 _
    exact inv_anti₀ hp1 hp2
  unfold noisyScaledMargin
  nlinarith

/-- **Theorem S6(ii) — Unique subcritical crossing `v_*(κ) ∈ (0, v_*]`**: whenever
`0 ≤ κ < κ_c(C, Lbar, K)`, the limiting margin `F_κ(v)` has a unique root `v_*(κ)` on `[0, 1)`,
satisfying `0 < v_*(κ) ≤ v_*`, negative on `[0, v_*(κ))`, and positive on `(v_*(κ), 1)`. -/
theorem existsUnique_noisy_crossing {K : ℕ} (hK : 2 ≤ K) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ_lt : κ < kappaCrit C P K) :
    ∃! vStar : ℝ, vStar ∈ Set.Ioo 0 1 ∧ noisyLimitingMargin C P K κ vStar = 0 := by
  have hv_mem := cssLimitingThreshold_mem_Ioo C P
  have hQ0_pos := Q_ro_zero_pos C P hK
  have hg0 : noisyScaledMargin C P K κ 0 < 0 := by
    have hκQ : κ * Q_ro C P K 0 < (cssMult C P C.zeroClass : ℝ) := by
      rwa [kappaCrit, lt_div_iff₀ hQ0_pos] at hκ_lt
    unfold noisyScaledMargin
    simp only [mul_zero, zero_sub, sub_zero, one_pow, inv_one, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rw [Q_ro_zero_eq_card] at hκQ
    linarith
  have hg_vstar : 0 ≤ noisyScaledMargin C P K κ (cssLimitingThreshold C P) := by
    unfold noisyScaledMargin cssLimitingThreshold
    have hN_pos : (0 : ℝ) < (cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ) := by
      have h0 : (0 : ℝ) < (cssMult C P C.zeroClass : ℝ) := by exact_mod_cast cssMult_zero_pos C P
      have h1 : (0 : ℝ) < (cssMult C P C.barLClass : ℝ) := by exact_mod_cast cssMult_barL_pos C P
      linarith
    have hcancel :
        ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ)) *
          ((cssMult C P C.zeroClass : ℝ) /
            ((cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ))) -
          (cssMult C P C.zeroClass : ℝ) = 0 := by
      field_simp [ne_of_gt hN_pos]; ring
    rw [hcancel, zero_add]
    refine mul_nonneg hκ0 (Finset.sum_nonneg fun Z _ => ?_)
    have h1mv : 0 < 1 - cssLimitingThreshold C P := sub_pos.mpr hv_mem.2
    positivity
  have hcont : ContinuousOn (noisyScaledMargin C P K κ) (Set.Icc 0 (cssLimitingThreshold C P)) := by
    unfold noisyScaledMargin
    refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) ?_
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun Z _ => ?_)
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun v hv => ?_
    have hv1 : v < 1 := lt_of_le_of_lt hv.2 hv_mem.2
    exact pow_ne_zero _ (ne_of_gt (sub_pos.mpr hv1))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (noisyScaledMargin C P K κ 0)
      (noisyScaledMargin C P K κ (cssLimitingThreshold C P)) := ⟨le_of_lt hg0, hg_vstar⟩
  obtain ⟨vStar, hvStar_icc, hvStar_eq⟩ :=
    intermediate_value_Icc (le_of_lt hv_mem.1) hcont h0_mem
  have hvStar_pos : 0 < vStar := by
    rcases eq_or_lt_of_le hvStar_icc.1 with rfl | hpos
    · linarith
    · exact hpos
  have hvStar_lt1 : vStar < 1 := lt_of_le_of_lt hvStar_icc.2 hv_mem.2
  have hF_zero : noisyLimitingMargin C P K κ vStar = 0 := by
    rw [noisyLimitingMargin_eq_mul_scaled C P hK κ hvStar_lt1, hvStar_eq, mul_zero]
  refine ⟨vStar, ⟨⟨hvStar_pos, hvStar_lt1⟩, hF_zero⟩, ?_⟩
  rintro v' ⟨hv'_ioo, hF'⟩
  have h1mv'_ne : (1 - v') ^ C.halfDist ≠ 0 := pow_ne_zero _ (ne_of_gt (sub_pos.mpr hv'_ioo.2))
  rw [noisyLimitingMargin_eq_mul_scaled C P hK κ hv'_ioo.2, mul_eq_zero] at hF'
  have hg' : noisyScaledMargin C P K κ v' = 0 := hF'.resolve_left h1mv'_ne
  have hmono := noisyScaledMargin_strictMono C P (K := K) hκ0
  exact hmono.injOn ⟨le_of_lt hv'_ioo.1, hv'_ioo.2⟩ ⟨le_of_lt hvStar_pos, hvStar_lt1⟩ (hg'.trans hvStar_eq.symm)

/-! ### 4. Joint scaling limits on the noisy witness record (Theorem S6(ii)) -/

/-- Rescaled noisy witness mass `p^{-(m+1)} W_q(σ̃*, ℓ)`. -/
noncomputable def rescaledNoisyWitness (K : ℕ) (p v q : ℝ) (ℓ : C.LogicalClass) : ℝ :=
  noisyJointMass C P K p v q (noisyWitnessRecord C P K) ℓ / p ^ (C.halfDist + 1)

/-- Uniform upper bound on `multiWordProb p (cssDeadTimeRet K v) Z` in terms of `p^(trajWeight Z)`. -/
lemma multiWordProb_cssDeadTime_le_pow {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (Z : Fin n → Fin (K + 1) → Bool) :
    multiWordProb p (cssDeadTimeRet K v) Z ≤ p ^ trajWeight Z := by
  by_cases hadm : isCSSDeadTimeTraj Z
  · obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p v hadm
    rw [hex]
    have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p + p * v := by nlinarith
    have ha1 : 1 - ((K : ℝ) + 1) * p + p * v ≤ 1 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
      nlinarith
    have h1 : (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) ≤ 1 := pow_le_one₀ ha0 ha1
    have h2 : (1 - v) ^ (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hv1) (by linarith)
    have h3 : v ^ (roundSupp Z 0 ∩ roundSupp Z (Fin.last K)).card ≤ 1 := pow_le_one₀ hv0 hv1
    have hp : 0 ≤ p ^ trajWeight Z := pow_nonneg hp0 _
    have h12 : p ^ trajWeight Z * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) ≤
        p ^ trajWeight Z := mul_le_of_le_one_right hp h1
    have h123 : p ^ trajWeight Z * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - trajWeight Z) *
        (1 - v) ^ (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card ≤
        p ^ trajWeight Z :=
      le_trans (mul_le_of_le_one_right (by positivity) h2) h12
    exact le_trans (mul_le_of_le_one_right (by positivity) h3) h123
  · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p v hadm]
    exact pow_nonneg hp0 _

set_option maxHeartbeats 800000 in
/-- **Theorem S6(ii) — Uniform joint-scaling limits on `σ̃*`**:
along any sequence `(p_j, q_j)` with `p_j → 0⁺`, `q_j → 0⁺`, and `q_j^{K μ_min} / p_j → κ ≥ 0`,
`p_j^{-(m+1)} W_q(σ̃*, ℓ)` converges uniformly over `v ∈ [0, 1]` to:
- `N_0 (1 - v)^{m+1}` for `ℓ = 0`,
- `N_{ℓ(Lbar)} v (1 - v)^m + κ Q_ro(v)` for `ℓ = ℓ(Lbar)`,
- `0` for every other class `ℓ ∉ {0, ℓ(Lbar)}`. -/
theorem noisy_witness_leading_limit {K : ℕ} (hK : 2 ≤ K)
    {p q : ℕ → ℝ} {κ : ℝ}
    (hp_pos : ∀ᶠ j in atTop, 0 < p j)
    (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j)
    (hq_zero : Tendsto q atTop (𝓝 0))
    (hkap : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (ℓ : C.LogicalClass) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |rescaledNoisyWitness C P K (p j) v (q j) ℓ -
        (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
         else if ℓ = C.barLClass then
           (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist + κ * Q_ro C P K v
         else 0)| < ε := by
  classical
  intro ε hε
  -- Ideal expansion from Theorem 2 (`cssWitnessMass_uniform_expansion`)
  obtain ⟨M_id, hM_id_pos, hM_id_all⟩ := cssWitnessMass_uniform_expansion C P hK
  -- Decompose trajectory set into:
  --  (1) `S_id`: `interFlipCount = 0` (exact ideal-syndrome histories, weighted by `(1 - q)^(K*r)`)
  --  (2) `S_m_min`: `trajWeight = m` and `interFlipCount = K * μ_min` (only when `ℓ = barLClass`)
  --  (3) `S_rem`: all other histories (each bounded uniformly by `C_rem * (p + q + q * q^{K μ}/p)`)
  let yStar := noisyWitnessRecord C P K
  let T_all : Finset (Fin n → Fin (K + 1) → Bool) :=
    Finset.univ.filter fun Z =>
      C.syndrome (terminalErr Z) = C.syndrome P.R ∧
      cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ
  have hT_all_eq :
      (Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
        C.syndrome (terminalErr Z) = yStar (Fin.last K) ∧
        cssTrajClass C (noisyRefCorr C P K yStar) Z = some ℓ) = T_all := by
    ext Z; simp [T_all, yStar, noisyWitnessRecord_last, noisyRefCorr_witness]
  let S_id := T_all.filter fun Z => interFlipCount (cumSyndromeRecord C Z) yStar = 0
  let S_noisy := T_all.filter fun Z => interFlipCount (cumSyndromeRecord C Z) yStar ≠ 0
  let S_m_min := S_noisy.filter fun Z =>
    isCSSDeadTimeTraj Z ∧ trajWeight Z = C.halfDist ∧
    interFlipCount (cumSyndromeRecord C Z) yStar = K * muMin C P
  let S_rem := S_noisy.filter fun Z =>
    ¬(isCSSDeadTimeTraj Z ∧ trajWeight Z = C.halfDist ∧
      interFlipCount (cumSyndromeRecord C Z) yStar = K * muMin C P)
  -- `S_id` sum equals `(1 - q)^(K*r) * cssWitnessMass C P K p v ℓ`
  have hS_id_eq : ∀ p' v' q' : ℝ,
      (∑ Z ∈ S_id, multiWordProb p' (cssDeadTimeRet K v') Z *
        noisyReadoutProb q' (cumSyndromeRecord C Z) yStar) =
      (1 - q') ^ (K * r) * cssWitnessMass C P K p' v' ℓ := by
    intro p' v' q'
    have hset : S_id = Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
        cssSyndromeRecord C Z = witnessRecord P K ∧
        cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ) := by
      ext Z
      simp only [S_id, T_all, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hsyn, hcls⟩, hfl⟩
        refine ⟨(cumSyndromeRecord_eq_noisyWitness_iff C P hK Z).mp ?_, hcls⟩
        funext t
        by_cases ht : t = Fin.last K
        · subst ht; rw [cumSyndromeRecord_last, noisyWitnessRecord_last, hsyn]
        · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
          exact (interFlipCount_eq_zero_iff _ _).mp hfl t'
      · rintro ⟨hinc, hcls⟩
        have hcum := (cumSyndromeRecord_eq_noisyWitness_iff C P hK Z).mpr hinc
        refine ⟨⟨?_, hcls⟩, (interFlipCount_eq_zero_iff _ _).mpr fun t => by rw [hcum]⟩
        have hL := congrFun hcum (Fin.last K)
        rwa [cumSyndromeRecord_last, noisyWitnessRecord_last] at hL
    rw [hset, cssWitnessMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hcum := (cumSyndromeRecord_eq_noisyWitness_iff C P hK Z).mpr (Finset.mem_filter.mp hZ).2.1
    have hfl : interFlipCount (cumSyndromeRecord C Z) yStar = 0 :=
      (interFlipCount_eq_zero_iff _ _).mpr fun t => by rw [hcum]
    have hlast : cumSyndromeRecord C Z (Fin.last K) = yStar (Fin.last K) := by rw [hcum]
    unfold noisyReadoutProb
    rw [if_pos hlast, hfl, pow_zero, one_mul, Nat.sub_zero, mul_comm]
  -- `S_m_min` equals `weightMMinChains` when `ℓ = barLClass`, and `∅` otherwise
  have hS_m_min_eq : S_m_min = if ℓ = C.barLClass then weightMMinChains C P K else ∅ := by
    have hKmu_pos : 0 < K * muMin C P := Nat.mul_pos (by omega) (muMin_ge_one C P)
    split_ifs with hℓ
    · subst hℓ
      ext Z
      simp only [S_m_min, S_noisy, T_all, weightMMinChains, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hsyn, _⟩, _⟩, hadm, hw, hfl⟩
        exact ⟨hadm, hw, hsyn, hfl⟩
      · rintro ⟨hadm, hw, hsyn, hfl⟩
        have hstr := weightM_traj_structure C P hK hadm hw hsyn
        have hcls : cssTrajClass C (P.S₁ ∪ P.S₂) Z = some C.barLClass := by
          simpa [noisyRefCorr_witness] using hstr.2.2.2.1
        refine ⟨⟨⟨hsyn, hcls⟩, ?_⟩, hadm, hw, hfl⟩
        rw [hfl]; omega
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro Z hZ
      simp only [S_m_min, S_noisy, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
      rcases hZ with ⟨⟨⟨hsyn, hcls⟩, _⟩, hadm, hw, _⟩
      have hstr := weightM_traj_structure C P hK hadm hw hsyn
      have hcls' : cssTrajClass C (P.S₁ ∪ P.S₂) Z = some C.barLClass := by
        simpa [noisyRefCorr_witness] using hstr.2.2.2.1
      exact hℓ (Option.some.inj (hcls.symm.trans hcls'))
  -- Exact formula for `S_m_min` when `ℓ = barLClass`
  have hS_m_min_val : ∀ p' v' q' : ℝ,
      (∑ Z ∈ weightMMinChains C P K, multiWordProb p' (cssDeadTimeRet K v') Z *
        noisyReadoutProb q' (cumSyndromeRecord C Z) yStar) =
      p' ^ C.halfDist * (1 - ((K : ℝ) + 1) * p' + p' * v') ^ (n - C.halfDist) *
        (q' ^ (K * muMin C P) * (1 - q') ^ (K * r - K * muMin C P)) * Q_ro C P K v' := by
    intro p' v' q'
    unfold Q_ro
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    simp only [weightMMinChains, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
    rcases hZ with ⟨hadm, hw, hsyn, hfl⟩
    have hstr := weightM_traj_structure C P hK hadm hw hsyn
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p' v' hadm
    have hinter_emp := hstr.2.1
    have hsd : (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card = bdCount Z := by
      have hdisj : Disjoint (roundSupp Z 0) (roundSupp Z (Fin.last K)) :=
        Finset.disjoint_iff_inter_eq_empty.mpr hinter_emp
      rw [symmDiff_eq_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj]; rfl
    have hlast : cumSyndromeRecord C Z (Fin.last K) = yStar (Fin.last K) := by
      dsimp only [yStar]; rw [cumSyndromeRecord_last, noisyWitnessRecord_last, hsyn]
    have htr : (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card +
        ∑ t ∈ interiorRounds K, (roundSupp Z t).card = C.halfDist := hw
    unfold noisyReadoutProb
    rw [hex, htr, hinter_emp, Finset.card_empty, pow_zero, mul_one, hsd, if_pos hlast, hfl]
    ring
  -- Bound on every term in `S_rem`
  have hS_rem_le : ∀ {p' v' q' : ℝ}, 0 < p' → ((K : ℝ) + 1) * p' ≤ 1 →
      0 ≤ v' → v' ≤ 1 → 0 ≤ q' → q' ≤ 1 →
      (∑ Z ∈ S_rem, multiWordProb p' (cssDeadTimeRet K v') Z *
        noisyReadoutProb q' (cumSyndromeRecord C Z) yStar) / p' ^ (C.halfDist + 1) ≤
      (S_rem.card : ℝ) * (p' + q' + q' * (q' ^ (K * muMin C P) / p')) := by
    intro p' v' q' hp'0 hp'K hv'0 hv'1 hq'0 hq'1
    have hpm1_pos : 0 < p' ^ (C.halfDist + 1) := pow_pos hp'0 _
    rw [Finset.sum_div]
    calc ∑ Z ∈ S_rem, (multiWordProb p' (cssDeadTimeRet K v') Z *
          noisyReadoutProb q' (cumSyndromeRecord C Z) yStar) / p' ^ (C.halfDist + 1)
        ≤ ∑ _Z ∈ S_rem, (p' + q' + q' * (q' ^ (K * muMin C P) / p')) := by
          refine Finset.sum_le_sum fun Z hZ => ?_
          simp only [S_rem, S_noisy, T_all, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
          rcases hZ with ⟨⟨⟨hsyn, _⟩, hfl_ne⟩, hnot_min⟩
          by_cases hadm : isCSSDeadTimeTraj Z
          · have hge_m : C.halfDist ≤ trajWeight Z :=
              le_trans (card_ge_halfDist_of_syndrome_R C P hsyn) (card_terminalErr_le_trajWeight hK hadm)
            have hmw_le := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hp'0) hp'K hv'0 hv'1 Z
            have hro_nn := noisyReadoutProb_nonneg hq'0 hq'1 (cumSyndromeRecord C Z) yStar
            have hro_le1 := noisyReadoutProb_le_one hq'0 hq'1 (cumSyndromeRecord C Z) yStar
            have hp_le1 : p' ≤ 1 := by
              have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
              nlinarith
            rcases lt_or_eq_of_le hge_m with hgt_m | heq_m
            · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hgt_m) with hge_m2 | heq_m1
              · -- `trajWeight Z ≥ m + 2` ⇒ bounded by `p'`
                have hpw : p' ^ trajWeight Z ≤ p' ^ (C.halfDist + 2) :=
                  pow_le_pow_of_le_one (le_of_lt hp'0) hp_le1 hge_m2
                have hnum : multiWordProb p' (cssDeadTimeRet K v') Z *
                    noisyReadoutProb q' (cumSyndromeRecord C Z) yStar ≤ p' ^ (C.halfDist + 2) :=
                  le_trans (mul_le_of_le_one_right (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp'0) hp'K hv'0 hv'1 Z) hro_le1)
                    (le_trans hmw_le hpw)
                have hdiv : p' ^ (C.halfDist + 2) / p' ^ (C.halfDist + 1) = p' := by
                  rw [pow_succ, mul_div_cancel_left₀ _ (ne_of_gt hpm1_pos)]
                calc (multiWordProb p' (cssDeadTimeRet K v') Z *
                      noisyReadoutProb q' (cumSyndromeRecord C Z) yStar) / p' ^ (C.halfDist + 1)
                    ≤ p' ^ (C.halfDist + 2) / p' ^ (C.halfDist + 1) :=
                      div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                  _ = p' := hdiv
                  _ ≤ p' + q' + q' * (q' ^ (K * muMin C P) / p') := by
                      have : 0 ≤ q' * (q' ^ (K * muMin C P) / p') := by positivity
                      linarith
              · -- `trajWeight Z = m + 1` with `interFlipCount ≥ 1` ⇒ bounded by `q'`
                have hfl1 : 1 ≤ interFlipCount (cumSyndromeRecord C Z) yStar := by omega
                have hro_q : noisyReadoutProb q' (cumSyndromeRecord C Z) yStar ≤ q' := by
                  unfold noisyReadoutProb
                  split_ifs
                  · have h1 : q' ^ interFlipCount (cumSyndromeRecord C Z) yStar ≤ q' ^ 1 :=
                      pow_le_pow_of_le_one hq'0 hq'1 hfl1
                    have h2 : (1 - q') ^ (K * r - interFlipCount (cumSyndromeRecord C Z) yStar) ≤ 1 :=
                      pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith)
                    rw [pow_one] at h1
                    exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _) h2) h1
                  · exact hq'0
                rw [← heq_m1] at hmw_le
                have hnum : multiWordProb p' (cssDeadTimeRet K v') Z *
                    noisyReadoutProb q' (cumSyndromeRecord C Z) yStar ≤ p' ^ (C.halfDist + 1) * q' :=
                  mul_le_mul hmw_le hro_q hro_nn (pow_nonneg (le_of_lt hp'0) _)
                calc (multiWordProb p' (cssDeadTimeRet K v') Z *
                      noisyReadoutProb q' (cumSyndromeRecord C Z) yStar) / p' ^ (C.halfDist + 1)
                    ≤ (p' ^ (C.halfDist + 1) * q') / p' ^ (C.halfDist + 1) :=
                      div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                  _ = q' := mul_div_cancel_left₀ _ (ne_of_gt hpm1_pos)
                  _ ≤ p' + q' + q' * (q' ^ (K * muMin C P) / p') := by
                      have : 0 ≤ q' * (q' ^ (K * muMin C P) / p') := by positivity
                      linarith
            · -- `trajWeight Z = m` with `interFlipCount ≥ K * μ_min + 1` ⇒ bounded by `q' * q'^{K μ}/p'`
              have hfl_ge := (weightM_traj_structure C P hK hadm heq_m.symm hsyn).2.2.2.2
              have hfl_ne_min : interFlipCount (cumSyndromeRecord C Z) yStar ≠ K * muMin C P :=
                fun h => hnot_min ⟨hadm, heq_m.symm, h⟩
              have hfl_gt : K * muMin C P + 1 ≤ interFlipCount (cumSyndromeRecord C Z) yStar := by
                dsimp only [yStar] at hfl_ne_min ⊢; omega
              have hro_q : noisyReadoutProb q' (cumSyndromeRecord C Z) yStar ≤
                  q' * q' ^ (K * muMin C P) := by
                unfold noisyReadoutProb
                split_ifs
                · have h1 : q' ^ interFlipCount (cumSyndromeRecord C Z) yStar ≤
                      q' ^ (K * muMin C P + 1) := pow_le_pow_of_le_one hq'0 hq'1 hfl_gt
                  have h2 : (1 - q') ^ (K * r - interFlipCount (cumSyndromeRecord C Z) yStar) ≤ 1 :=
                    pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith)
                  rw [pow_succ'] at h1
                  exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _) h2) h1
                · positivity
              rw [← heq_m] at hmw_le
              have hnum : multiWordProb p' (cssDeadTimeRet K v') Z *
                  noisyReadoutProb q' (cumSyndromeRecord C Z) yStar ≤
                  p' ^ C.halfDist * (q' * q' ^ (K * muMin C P)) :=
                mul_le_mul hmw_le hro_q hro_nn (pow_nonneg (le_of_lt hp'0) _)
              have hdiv_eq :
                  (p' ^ C.halfDist * (q' * q' ^ (K * muMin C P))) / p' ^ (C.halfDist + 1) =
                  q' * (q' ^ (K * muMin C P) / p') := by
                rw [pow_succ]; field_simp [ne_of_gt hp'0]
              calc (multiWordProb p' (cssDeadTimeRet K v') Z *
                    noisyReadoutProb q' (cumSyndromeRecord C Z) yStar) / p' ^ (C.halfDist + 1)
                  ≤ (p' ^ C.halfDist * (q' * q' ^ (K * muMin C P))) / p' ^ (C.halfDist + 1) :=
                    div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                _ = q' * (q' ^ (K * muMin C P) / p') := hdiv_eq
                _ ≤ p' + q' + q' * (q' ^ (K * muMin C P) / p') := by linarith
          · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p' v' hadm, zero_mul, zero_div]
            positivity
      _ = (S_rem.card : ℝ) * (p' + q' + q' * (q' ^ (K * muMin C P) / p')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Combine convergence of the three pieces uniformly over `v ∈ [0, 1]`!
  have h1mq_tend : Tendsto (fun j => (1 - q j) ^ (K * r)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).pow (K * r)
  have hrem_tend : Tendsto (fun j =>
      (S_rem.card : ℝ) * (p j + q j + q j * (q j ^ (K * muMin C P) / p j))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j => p j + q j + q j * (q j ^ (K * muMin C P) / p j)) atTop (𝓝 0) := by
      simpa using (hp_zero.add hq_zero).add (hq_zero.mul hkap)
    simpa using tendsto_const_nhds.mul h0
  have hbase_tend : Tendsto (fun j =>
      (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ((K : ℝ) + 1))).mul hp_zero)).pow (n - C.halfDist)
  have hkap_term_tend : Tendsto (fun j =>
      (q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)) atTop (𝓝 κ) := by
    have hqpow : Tendsto (fun j => (1 - q j) ^ (K * r - K * muMin C P)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).pow (K * r - K * muMin C P)
    simpa using hkap.mul hqpow
  -- Extract eventually-true bounds on `p j`, `q j`, and each scalar error term
  have hp_small : ∀ᶠ j in atTop, p j < 1 / (2 * ((K : ℝ) + 1)) :=
    (tendsto_order.mp hp_zero).2 _ (by positivity)
  have hq_le1 : ∀ᶠ j in atTop, q j ≤ 1 :=
    ((tendsto_order.mp hq_zero).2 1 (by norm_num)).mono fun _ h => le_of_lt h
  have hM_bound : ∀ᶠ j in atTop, M_id * p j < ε / 4 := by
    have ht : Tendsto (fun j => M_id * p j) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hp_zero
    exact (tendsto_order.mp ht).2 (ε / 4) (by positivity)
  have hrem_small : ∀ᶠ j in atTop,
      (S_rem.card : ℝ) * (p j + q j + q j * (q j ^ (K * muMin C P) / p j)) < ε / 4 :=
    (tendsto_order.mp hrem_tend).2 (ε / 4) (by positivity)
  let N_lead : ℝ :=
    if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ)
    else if ℓ = C.barLClass then (cssMult C P C.barLClass : ℝ) else 0
  have hN_lead_nn : 0 ≤ N_lead := by dsimp only [N_lead]; split_ifs <;> positivity
  have h1mq_small : ∀ᶠ j in atTop,
      |(1 - q j) ^ (K * r) - 1| * (N_lead + 1) < ε / 4 := by
    have ht : Tendsto (fun j => |(1 - q j) ^ (K * r) - 1| * (N_lead + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j => |(1 - q j) ^ (K * r) - 1|) atTop (𝓝 0) := by
        simpa using (h1mq_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
      simpa using h1.mul (tendsto_const_nhds (x := N_lead + 1))
    exact (tendsto_order.mp ht).2 (ε / 4) (by positivity)
  have hQ0_pos := Q_ro_zero_pos C P hK
  have hkap_err_small : ∀ᶠ j in atTop,
      (|(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P) - κ| +
        |(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)| *
          (1 - (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist))) * Q_ro C P K 0 < ε / 4 := by
    have ht1 : Tendsto (fun j =>
        |(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P) - κ|) atTop (𝓝 0) := by
      simpa using (hkap_term_tend.sub (tendsto_const_nhds (x := κ))).abs
    have ht2 : Tendsto (fun j =>
        |(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)| *
          (1 - (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist))) atTop (𝓝 0) := by
      simpa using hkap_term_tend.abs.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hbase_tend)
    have ht : Tendsto (fun j =>
        (|(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P) - κ| +
          |(q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)| *
            (1 - (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist))) * Q_ro C P K 0) atTop (𝓝 0) := by
      simpa using (ht1.add ht2).mul (tendsto_const_nhds (x := Q_ro C P K 0))
    exact (tendsto_order.mp ht).2 (ε / 4) (by positivity)
  filter_upwards [hp_pos, hp_small, hq_nn, hq_le1, hM_bound, hrem_small, h1mq_small, hkap_err_small]
    with j hpj hpj_sm hqj0 hqj1 hMj hremj h1mqj hkapj
  intro v hv
  have hpjK : ((K : ℝ) + 1) * p j ≤ 1 := by
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))).mp hpj_sm
    linarith
  have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
  -- Partition `noisyJointMass` into `S_id + S_m_min + S_rem`
  have hsplit : noisyJointMass C P K (p j) v (q j) yStar ℓ =
      (∑ Z ∈ S_id, multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) +
      (∑ Z ∈ S_m_min, multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) +
      (∑ Z ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) := by
    unfold noisyJointMass
    rw [hT_all_eq]
    have h1 := (Finset.sum_filter_add_sum_filter_not T_all
      (fun Z => interFlipCount (cumSyndromeRecord C Z) yStar = 0)
      (fun Z => multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not S_noisy
      (fun Z => isCSSDeadTimeTraj Z ∧ trajWeight Z = C.halfDist ∧
        interFlipCount (cumSyndromeRecord C Z) yStar = K * muMin C P)
      (fun Z => multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar)).symm
    dsimp only [S_id, S_noisy, S_m_min, S_rem] at h1 h2 ⊢
    linarith
  -- Ideal piece error
  let idealLead : ℝ :=
    if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
    else if ℓ = C.barLClass then (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist
    else 0
  have hideal_err : |cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1) - idealLead| ≤ M_id * p j := by
    have h := hM_id_all (p j) v (le_of_lt hpj) hpjK hv.1 hv.2
    have heq : cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1) - idealLead =
        (cssWitnessMass C P K (p j) v ℓ - idealLead * p j ^ (C.halfDist + 1)) / p j ^ (C.halfDist + 1) := by
      field_simp [ne_of_gt hpm1_pos]
    rw [heq, abs_div, abs_of_pos hpm1_pos, div_le_iff₀ hpm1_pos]
    have hpow : M_id * p j * p j ^ (C.halfDist + 1) = M_id * p j ^ (C.halfDist + 2) := by
      rw [pow_succ]; ring
    rw [hpow]
    dsimp only [idealLead]
    by_cases h0 : ℓ = C.zeroClass
    · subst h0; simp only [↓reduceIte]
      simpa [mul_comm, mul_assoc, mul_left_comm] using h.1
    · by_cases hb : ℓ = C.barLClass
      · subst hb; simp only [h0, ↓reduceIte]
        simpa [mul_comm, mul_assoc, mul_left_comm] using h.2.1
      · simp only [h0, hb, ↓reduceIte, zero_mul, sub_zero]
        have ho := h.2.2 ℓ h0 hb
        rw [abs_of_nonneg ho.1]
        exact ho.2
  have hidealLead_abs : |idealLead| ≤ N_lead := by
    dsimp only [idealLead, N_lead]
    split_ifs
    · rw [abs_of_nonneg (by have := hv.2; positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith [hv.1]))
    · rw [abs_of_nonneg (by have := hv.1; have := hv.2; positivity)]
      have h1 : v * (1 - v) ^ C.halfDist ≤ 1 := by
        have hp : (1 - v) ^ C.halfDist ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith [hv.1])
        nlinarith [hv.1, hv.2]
      calc (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist
          = (cssMult C P C.barLClass : ℝ) * (v * (1 - v) ^ C.halfDist) := by ring
        _ ≤ (cssMult C P C.barLClass : ℝ) := mul_le_of_le_one_right (by positivity) h1
    · simp
  have hpiece1 :
      |(1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1)) - idealLead| <
        ε / 4 + ε / 4 := by
    have h1 : (1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1)) - idealLead =
        (1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1) - idealLead) +
        ((1 - q j) ^ (K * r) - 1) * idealLead := by ring
    rw [h1]
    have hqpow_le1 : |(1 - q j) ^ (K * r)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hqj1) _)]
      exact pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith)
    have ht1 : |(1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1) - idealLead)| < ε / 4 := by
      rw [abs_mul]
      calc |(1 - q j) ^ (K * r)| * |cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1) - idealLead|
          ≤ 1 * (M_id * p j) := mul_le_mul hqpow_le1 hideal_err (abs_nonneg _) zero_le_one
        _ < ε / 4 := by linarith
    have ht2 : |((1 - q j) ^ (K * r) - 1) * idealLead| < ε / 4 := by
      rw [abs_mul]
      calc |(1 - q j) ^ (K * r) - 1| * |idealLead|
          ≤ |(1 - q j) ^ (K * r) - 1| * (N_lead + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < ε / 4 := h1mqj
    linarith [abs_add_le
      ((1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1) - idealLead))
      (((1 - q j) ^ (K * r) - 1) * idealLead)]
  -- Piece 2 (`S_m_min`) error
  let roLead : ℝ := if ℓ = C.barLClass then κ * Q_ro C P K v else 0
  have hpiece2 :
      |(∑ Z ∈ S_m_min, multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1) - roLead| < ε / 4 := by
    rw [hS_m_min_eq]
    dsimp only [roLead]
    split_ifs with hℓ
    · rw [hS_m_min_val]
      let K_j : ℝ := (q j ^ (K * muMin C P) / p j) * (1 - q j) ^ (K * r - K * muMin C P)
      let B_j : ℝ := (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist)
      have hrewrite :
          (p j ^ C.halfDist * B_j * (q j ^ (K * muMin C P) * (1 - q j) ^ (K * r - K * muMin C P)) *
            Q_ro C P K v) / p j ^ (C.halfDist + 1) = B_j * K_j * Q_ro C P K v := by
        dsimp only [K_j]
        rw [pow_succ]; field_simp [ne_of_gt hpj]
      rw [hrewrite]
      have hQ_le : Q_ro C P K v ≤ Q_ro C P K 0 := by
        rw [Q_ro_zero_eq_card, Q_ro]
        calc ∑ Z ∈ weightMMinChains C P K, (1 - v) ^ bdCount Z
            ≤ ∑ _Z ∈ weightMMinChains C P K, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith [hv.1])
          _ = ((weightMMinChains C P K).card : ℝ) := by simp
      have hB_lo : (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist) ≤ B_j :=
        pow_le_pow_left₀ (by linarith only [hpjK]) (by linarith only [mul_nonneg (le_of_lt hpj) hv.1]) _
      have hB_hi : B_j ≤ 1 := by
        dsimp only [B_j]
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
        have h1 : 0 ≤ 1 - ((K : ℝ) + 1) * p j + p j * v := by
          linarith only [hpjK, mul_nonneg (le_of_lt hpj) hv.1]
        have h2 : 1 - ((K : ℝ) + 1) * p j + p j * v ≤ 1 := by
          linarith only [mul_le_mul_of_nonneg_left hv.2 (le_of_lt hpj),
            mul_le_mul_of_nonneg_right hK1 (le_of_lt hpj)]
        exact pow_le_one₀ h1 h2
      have hB_diff : |B_j - 1| ≤ 1 - (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist) := by
        rw [abs_of_nonpos (by linarith only [hB_hi])]; linarith only [hB_lo]
      have hdiff : B_j * K_j * Q_ro C P K v - κ * Q_ro C P K v =
          ((K_j - κ) + K_j * (B_j - 1)) * Q_ro C P K v := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (Q_ro_nonneg C P K hv.2)]
      have htri : |(K_j - κ) + K_j * (B_j - 1)| ≤
          |K_j - κ| + |K_j| * (1 - (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist)) := by
        calc |(K_j - κ) + K_j * (B_j - 1)|
            ≤ |K_j - κ| + |K_j * (B_j - 1)| := abs_add_le _ _
          _ = |K_j - κ| + |K_j| * |B_j - 1| := by rw [abs_mul]
          _ ≤ |K_j - κ| + |K_j| * (1 - (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist)) := by
              gcongr
      calc |(K_j - κ) + K_j * (B_j - 1)| * Q_ro C P K v
          ≤ (|K_j - κ| + |K_j| * (1 - (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist))) * Q_ro C P K 0 :=
            mul_le_mul htri hQ_le (Q_ro_nonneg C P K hv.2) (by
              have hKp_nn : 0 ≤ ((K : ℝ) + 1) * p j := by positivity
              have hpow1 : (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist) ≤ 1 :=
                pow_le_one₀ (by linarith only [hpjK]) (by linarith only [hKp_nn])
              have hsub_nn : 0 ≤ 1 - (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist) := by linarith only [hpow1]
              positivity)
        _ < ε / 4 := hkapj
    · simp only [Finset.sum_empty, zero_div, sub_zero, abs_zero]
      positivity
  -- Piece 3 (`S_rem`) error
  have hpiece3 :
      |(∑ Z ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1)| < ε / 4 := by
    have hnn : 0 ≤ (∑ Z ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1) :=
      div_nonneg (Finset.sum_nonneg fun Z _ =>
        mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK hv.1 hv.2 Z)
          (noisyReadoutProb_nonneg hqj0 hqj1 _ _)) (le_of_lt hpm1_pos)
    rw [abs_of_nonneg hnn]
    exact lt_of_le_of_lt (hS_rem_le hpj hpjK hv.1 hv.2 hqj0 hqj1) hremj
  -- Assemble all three pieces
  have htarget_eq :
      (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
       else if ℓ = C.barLClass then
         (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist + κ * Q_ro C P K v
       else 0) = idealLead + roLead := by
    dsimp only [idealLead, roLead]
    have hne := C.barLClass_ne_zeroClass
    by_cases h0 : ℓ = C.zeroClass
    · simp [h0, hne.symm]
    · by_cases hb : ℓ = C.barLClass
      · simp [hb, hne]
      · simp [h0, hb]
  unfold rescaledNoisyWitness
  rw [hsplit, hS_id_eq, add_div, add_div, mul_div_assoc, htarget_eq]
  have hrew :
      (1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1)) +
        (∑ Z ∈ S_m_min, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1) +
        (∑ Z ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1) -
        (idealLead + roLead) =
      ((1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1)) - idealLead) +
      ((∑ Z ∈ S_m_min, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1) - roLead) +
      ((∑ Z ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1)) := by ring
  rw [hrew]
  have h1 := abs_add_le
    (((1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1)) - idealLead) +
      ((∑ Z ∈ S_m_min, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1) - roLead))
    ((∑ Z ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1))
  have h2 := abs_add_le
    ((1 - q j) ^ (K * r) * (cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1)) - idealLead)
    ((∑ Z ∈ S_m_min, multiWordProb (p j) (cssDeadTimeRet K v) Z *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1) - roLead)
  linarith

/-! ### 5. Uniform terminal minimum-weight Bayes-risk bound & Theorem S6(iii) -/

/-- Terminal minimum-weight decoder `δ_term(σ̃_{1:K+1})`: discards noisy intermediate rounds and
returns the logical class of `mwRoundCorr C (y (Fin.last K))` relative to `noisyRefCorr`. -/
noncomputable def termMWDecoderFun (K : ℕ) (y : Fin (K + 1) → Fin r → Bool) : C.LogicalClass := by
  classical
  let eHat := mwRoundCorr C (y (Fin.last K))
  exact if h : C.inKer (symmDiff eHat (noisyRefCorr C P K y)) then C.classOf _ h else C.zeroClass

lemma termMWDecoderFun_correct_of_low_weight {K : ℕ} {Z : Fin n → Fin (K + 1) → Bool}
    {y : Fin (K + 1) → Fin r → Bool}
    (hsyn : C.syndrome (terminalErr Z) = y (Fin.last K))
    (hlow : (terminalErr Z).card ≤ C.halfDist) :
    cssTrajClass C (noisyRefCorr C P K y) Z = some (termMWDecoderFun C P K y) := by
  classical
  have hex : ∃ e : Finset (Fin n), C.syndrome e = y (Fin.last K) ∧ e.card ≤ C.halfDist :=
    ⟨terminalErr Z, hsyn, hlow⟩
  have hmw : C.syndrome (mwRoundCorr C (y (Fin.last K))) = y (Fin.last K) ∧
      (mwRoundCorr C (y (Fin.last K))).card ≤ C.halfDist := by
    unfold mwRoundCorr; rw [dif_pos hex]; exact hex.choose_spec
  have hkerZ := noisyRefCorr_syndrome_compat C P hsyn
  have hkerHat := noisyRefCorr_syndrome_compat C P hmw.1
  have hdiff_ker : C.inKer (symmDiff (terminalErr Z) (mwRoundCorr C (y (Fin.last K)))) :=
    (C.syndrome_eq_iff_symmDiff_inKer _ _).mp (hsyn.trans hmw.1.symm)
  have hdiff_lt : (symmDiff (terminalErr Z) (mwRoundCorr C (y (Fin.last K)))).card < 2 * C.halfDist + 1 := by
    have hle := card_symmDiff_le_add (terminalErr Z) (mwRoundCorr C (y (Fin.last K)))
    omega
  have hdiff_stab : symmDiff (terminalErr Z) (mwRoundCorr C (y (Fin.last K))) ∈ C.stabX :=
    C.mem_stabX_of_inKer_of_card_lt hdiff_ker hdiff_lt
  unfold cssTrajClass termMWDecoderFun
  rw [dif_pos hkerZ, dif_pos hkerHat]
  congr 1
  rw [C.classOf_eq_iff, symmDiff_cancel_right_both]
  exact hdiff_stab

/-- Per-qubit probability that a qubit faults at least once across `K + 1` rounds under dead-time
renewal parameters `(p, v)` is at most `(K + 1) * p`. -/
lemma sum_wordProb_nonempty_le {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hv0 : 0 ≤ v) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin (K + 1) → Bool => z ≠ fun _ => false),
      wordProb p (cssDeadTimeRet K v) z ≤ ((K : ℝ) + 1) * p := by
  have htot := sum_wordProb (T := K + 1) p (cssDeadTimeRet K v)
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (K + 1) → Bool)))
    (f := fun z => wordProb p (cssDeadTimeRet K v) z) (a := fun _ => false) (Finset.mem_univ _)
  have hfilt : Finset.univ.filter (fun z : Fin (K + 1) → Bool => z ≠ fun _ => false) =
      Finset.univ.erase (fun _ => false) := by
    ext z; simp
  rw [hfilt]
  have hzero : wordProb (T := K + 1) p (cssDeadTimeRet K v) (fun _ => false) = 1 - ((K : ℝ) + 1) * p + p * v := by
    have h := wordProb_deadTime_succ hK p v
      (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v) (fun _ => false)
    have hws : wordSupport (fun _ : Fin (K + 1) => false) = ∅ := by ext t; simp [wordSupport]
    rw [hws, if_pos rfl] at h
    exact h
  linarith [mul_nonneg hp0 hv0]

/-- Probability that every qubit in `S ⊆ Fin n` faults at least once across `K + 1` rounds is at
most `((K + 1) * p)^|S|`. -/
lemma sum_multiWordProb_all_active_le {K : ℕ} (hK : 2 ≤ K) {p v : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (S : Finset (Fin n)) :
    ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
        ∀ i ∈ S, Z i ≠ fun _ => false),
      multiWordProb p (cssDeadTimeRet K v) Z ≤ (((K : ℝ) + 1) * p) ^ S.card := by
  let f : Fin n → (Fin (K + 1) → Bool) → ℝ := fun i z =>
    if i ∈ S then (if z ≠ fun _ => false then wordProb p (cssDeadTimeRet K v) z else 0)
    else wordProb p (cssDeadTimeRet K v) z
  have hfilt : ∀ Z : Fin n → Fin (K + 1) → Bool,
      (if ∀ i ∈ S, Z i ≠ fun _ => false then multiWordProb p (cssDeadTimeRet K v) Z else 0) =
      ∏ i : Fin n, f i (Z i) := by
    intro Z
    by_cases hS : ∀ i ∈ S, Z i ≠ fun _ => false
    · rw [if_pos hS]
      unfold multiWordProb
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [f]
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos (hS i hi)]
      · rw [if_neg hi]
    · rw [if_neg hS]
      push Not at hS
      rcases hS with ⟨i, hiS, hiz⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f, hiS, hiz]
  rw [Finset.sum_filter]
  simp_rw [hfilt]
  rw [← Fintype.prod_sum]
  have hsite_nn : ∀ i : Fin n, 0 ≤ ∑ z : Fin (K + 1) → Bool, f i z := by
    intro i
    refine Finset.sum_nonneg fun z _ => ?_
    dsimp only [f]
    split_ifs <;> first | exact wordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 z | exact le_rfl
  have hsite_le : ∀ i : Fin n,
      ∑ z : Fin (K + 1) → Bool, f i z ≤ if i ∈ S then ((K : ℝ) + 1) * p else 1 := by
    intro i
    dsimp only [f]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, ← Finset.sum_filter]
      exact sum_wordProb_nonempty_le hK hp0 hv0
    · simp only [hi, ↓reduceIte]
      exact le_of_eq (sum_wordProb p (cssDeadTimeRet K v))
  calc ∏ i : Fin n, ∑ z : Fin (K + 1) → Bool, f i z
      ≤ ∏ i : Fin n, (if i ∈ S then ((K : ℝ) + 1) * p else 1) :=
        Finset.prod_le_prod (fun i _ => hsite_nn i) (fun i _ => hsite_le i)
    _ = (((K : ℝ) + 1) * p) ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        have hf : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
        rw [hf]

/-- **Theorem S6(iii) — Uniform terminal Bayes-risk upper bound (Eq. (S50))**:
`R_h* ≤ R_h(δ_term) ≤ C(n, m + 1) (K + 1)^{m+1} p^{m+1} = B_term p^{m+1}` uniformly for **all**
intermediate readout error rates `q ∈ [0, 1]`. -/
theorem noisy_terminal_bayesRisk_le_union {K : ℕ} (hK : 2 ≤ K) {p v q : ℝ}
    (hp0 : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bayesRisk (noisyJointMass C P K p v q) ≤
      ((Nat.choose n (C.halfDist + 1) : ℝ) * ((K : ℝ) + 1) ^ (C.halfDist + 1)) *
        p ^ (C.halfDist + 1) := by
  let δTerm := deterministicDecoder (termMWDecoderFun C P K)
  refine le_trans (bayesRisk_le_risk _ δTerm) ?_
  -- Express risk of deterministic `δTerm` as a sum over `(y, Z)` where `Z` fails `termMWDecoderFun`
  have hrisk_le : risk (noisyJointMass C P K p v q) δTerm ≤
      ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
          C.halfDist + 1 ≤ (terminalErr Z).card),
        multiWordProb p (cssDeadTimeRet K v) Z := by
    unfold risk noisyJointMass δTerm deterministicDecoder
    have hinner : ∀ y : Fin (K + 1) → Fin r → Bool,
        ∑ ℓ : C.LogicalClass,
          (∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
              C.syndrome (terminalErr Z) = y (Fin.last K) ∧
              cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ),
            multiWordProb p (cssDeadTimeRet K v) Z *
              noisyReadoutProb q (cumSyndromeRecord C Z) y) *
          (1 - if ℓ = termMWDecoderFun C P K y then (1 : ℝ) else 0) ≤
        ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            C.halfDist + 1 ≤ (terminalErr Z).card),
          multiWordProb p (cssDeadTimeRet K v) Z *
            noisyReadoutProb q (cumSyndromeRecord C Z) y := by
      intro y
      have hite : ∀ ℓ : C.LogicalClass,
          (∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
              C.syndrome (terminalErr Z) = y (Fin.last K) ∧
              cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ),
            multiWordProb p (cssDeadTimeRet K v) Z *
              noisyReadoutProb q (cumSyndromeRecord C Z) y) *
          (1 - if ℓ = termMWDecoderFun C P K y then (1 : ℝ) else 0) =
          if ℓ ≠ termMWDecoderFun C P K y then
            ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
                C.syndrome (terminalErr Z) = y (Fin.last K) ∧
                cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ),
              multiWordProb p (cssDeadTimeRet K v) Z *
                noisyReadoutProb q (cumSyndromeRecord C Z) y
          else 0 := by
        intro ℓ; by_cases h : ℓ = termMWDecoderFun C P K y <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun Z _ _ =>
          mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Z)
            (noisyReadoutProb_nonneg hq0 hq1 _ _)
        intro Z hZ
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
        rcases hZ with ⟨ℓ, hℓne, hsyn, hcls⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hlt
        have hlow : (terminalErr Z).card ≤ C.halfDist := by omega
        have hok := termMWDecoderFun_correct_of_low_weight C P hsyn hlow
        exact hℓne (Option.some.inj (hcls.symm.trans hok))
      · intro ℓ₁ _ ℓ₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro Z h1 h2
        exact hne (Option.some.inj ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
    calc ∑ y : Fin (K + 1) → Fin r → Bool,
          ∑ ℓ : C.LogicalClass,
            (∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
                C.syndrome (terminalErr Z) = y (Fin.last K) ∧
                cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ),
              multiWordProb p (cssDeadTimeRet K v) Z *
                noisyReadoutProb q (cumSyndromeRecord C Z) y) *
            (1 - if ℓ = termMWDecoderFun C P K y then (1 : ℝ) else 0)
        ≤ ∑ y : Fin (K + 1) → Fin r → Bool,
            ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
                C.halfDist + 1 ≤ (terminalErr Z).card),
              multiWordProb p (cssDeadTimeRet K v) Z *
                noisyReadoutProb q (cumSyndromeRecord C Z) y :=
          Finset.sum_le_sum fun y _ => hinner y
      _ = ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
              C.halfDist + 1 ≤ (terminalErr Z).card),
            multiWordProb p (cssDeadTimeRet K v) Z *
              (∑ y : Fin (K + 1) → Fin r → Bool, noisyReadoutProb q (cumSyndromeRecord C Z) y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Z _ => by rw [← Finset.mul_sum]
      _ = ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
              C.halfDist + 1 ≤ (terminalErr Z).card),
            multiWordProb p (cssDeadTimeRet K v) Z := by
          refine Finset.sum_congr rfl fun Z _ => by rw [sum_noisyReadoutProb_eq_one, mul_one]
  -- Cover `{(terminalErr Z).card ≥ m + 1}` by `S ∈ powersetCard (m + 1) univ`
  have hcover :
      (Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
          C.halfDist + 1 ≤ (terminalErr Z).card) ⊆
      (Finset.univ.powersetCard (C.halfDist + 1)).biUnion fun S =>
        Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool => ∀ i ∈ S, Z i ≠ fun _ => false := by
    intro Z hZ
    have hcard : C.halfDist + 1 ≤ (terminalErr Z).card := (Finset.mem_filter.mp hZ).2
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hiS hzero
    have hiT : i ∈ terminalErr Z := hSsub hiS
    simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
      roundSupp, hzero] at hiT
    simp at hiT
  have hbi_le : ∀ (s : Finset (Finset (Fin n)))
      (t : Finset (Fin n) → Finset (Fin n → Fin (K + 1) → Bool)),
      ∑ Z ∈ s.biUnion t, multiWordProb p (cssDeadTimeRet K v) Z ≤
      ∑ S ∈ s, ∑ Z ∈ t S, multiWordProb p (cssDeadTimeRet K v) Z := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert has]
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t)
        (f := fun Z => multiWordProb p (cssDeadTimeRet K v) Z)
      have hnn : 0 ≤ ∑ Z ∈ t a ∩ s.biUnion t, multiWordProb p (cssDeadTimeRet K v) Z :=
        Finset.sum_nonneg fun Z _ => multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Z
      linarith
  calc risk (noisyJointMass C P K p v q) δTerm
      ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
            C.halfDist + 1 ≤ (terminalErr Z).card),
          multiWordProb p (cssDeadTimeRet K v) Z := hrisk_le
    _ ≤ ∑ Z ∈ (Finset.univ.powersetCard (C.halfDist + 1)).biUnion (fun S =>
            Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool => ∀ i ∈ S, Z i ≠ fun _ => false),
          multiWordProb p (cssDeadTimeRet K v) Z :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun Z _ _ =>
          multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Z
    _ ≤ ∑ S ∈ Finset.univ.powersetCard (C.halfDist + 1),
          ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool => ∀ i ∈ S, Z i ≠ fun _ => false),
            multiWordProb p (cssDeadTimeRet K v) Z := hbi_le _ _
    _ ≤ ∑ _S ∈ Finset.univ.powersetCard (C.halfDist + 1),
          (((K : ℝ) + 1) * p) ^ (C.halfDist + 1) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [← (Finset.mem_powersetCard.mp hS).2]
        exact sum_multiWordProb_all_active_le hK hp0 hpK hv0 hv1 S
    _ = ((Nat.choose n (C.halfDist + 1) : ℝ) * ((K : ℝ) + 1) ^ (C.halfDist + 1)) *
          p ^ (C.halfDist + 1) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_pow]
        ring

/-- **Theorem S6(iii) — Nonvanishing relative minimax excess risk under imperfect syndrome extraction**:
along any sequence `(p_j, q_j) → (0⁺, 0⁺)` with `q_j^{K μ_min} / p_j → κ ∈ [0, κ_c)`, and any fixed
`v_B ∈ (0, 1)` with `F_κ(v_B) > 0` (every `v_B ∈ (v_*(κ), 1)`), for every `ε > 0` and all
sufficiently large `j`, both Bayes risks are strictly positive and **every** common randomized
decoder `δ` satisfies
`max_{h ∈ {A, B}} (R_h(δ) - R_h*) / R_h* ≥ a(κ) b(κ) / ((a(κ) + b(κ)) B_term) - ε > 0`. -/
theorem theorem_S6_noisy_relative_minimax {K : ℕ} (hK : 2 ≤ K)
    {p q : ℕ → ℝ} {κ vB : ℝ}
    (hκ0 : 0 ≤ κ) (hκ_lt : κ < kappaCrit C P K)
    (hvB_pos : 0 < vB) (hvB_lt1 : vB < 1)
    (hb_pos : 0 < noisyLimitingMargin C P K κ vB)
    (hp_pos : ∀ᶠ j in atTop, 0 < p j)
    (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j)
    (hq_zero : Tendsto q atTop (𝓝 0))
    (hkap : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ)) :
    let a : ℝ := (cssMult C P C.zeroClass : ℝ) - κ * Q_ro C P K 0
    let b : ℝ := noisyLimitingMargin C P K κ vB
    let B : ℝ := (Nat.choose n (C.halfDist + 1) : ℝ) * ((K : ℝ) + 1) ^ (C.halfDist + 1)
    0 < a ∧ 0 < b ∧ 0 < B ∧ 0 < a * b / ((a + b) * B) ∧
    ∀ ε > 0, ∀ᶠ j in atTop,
      0 < bayesRisk (noisyJointMass C P K (p j) (p j) (q j)) ∧
      0 < bayesRisk (noisyJointMass C P K (p j) vB (q j)) ∧
      ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
        a * b / ((a + b) * B) - ε ≤
          max ((risk (noisyJointMass C P K (p j) (p j) (q j)) δ -
                bayesRisk (noisyJointMass C P K (p j) (p j) (q j))) /
                bayesRisk (noisyJointMass C P K (p j) (p j) (q j)))
              ((risk (noisyJointMass C P K (p j) vB (q j)) δ -
                bayesRisk (noisyJointMass C P K (p j) vB (q j))) /
                bayesRisk (noisyJointMass C P K (p j) vB (q j))) := by
  classical
  dsimp only
  set a : ℝ := (cssMult C P C.zeroClass : ℝ) - κ * Q_ro C P K 0
  set b : ℝ := noisyLimitingMargin C P K κ vB
  set B : ℝ := (Nat.choose n (C.halfDist + 1) : ℝ) * ((K : ℝ) + 1) ^ (C.halfDist + 1)
  have hQ0_pos := Q_ro_zero_pos C P hK
  have ha_pos : 0 < a := by
    have h := (lt_div_iff₀ hQ0_pos).mp hκ_lt
    dsimp only [a]; linarith
  have hB_pos : 0 < B := by
    have hn : C.halfDist + 1 ≤ n := by
      have hL : C.minLogical.card ≤ n := by simpa using Finset.card_le_univ C.minLogical
      rw [C.minLogical_card] at hL; omega
    have hch : 0 < Nat.choose n (C.halfDist + 1) := Nat.choose_pos hn
    dsimp only [B]
    have hchR : (0 : ℝ) < (Nat.choose n (C.halfDist + 1) : ℝ) := by exact_mod_cast hch
    positivity
  have hrel_pos : 0 < a * b / ((a + b) * B) := by positivity
  refine ⟨ha_pos, hb_pos, hB_pos, hrel_pos, ?_⟩
  intro ε hε
  -- Continuity of `(a', b') ↦ a' b' / ((a' + b') B)` at `(a, b)` gives `η > 0`
  have hcont : ContinuousAt (fun x : ℝ × ℝ => x.1 * x.2 / ((x.1 + x.2) * B)) (a, b) := by
    refine ContinuousAt.div (continuousAt_fst.mul continuousAt_snd)
      ((continuousAt_fst.add continuousAt_snd).mul continuousAt_const) ?_
    exact ne_of_gt (mul_pos (add_pos ha_pos hb_pos) hB_pos)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hcont ε hε
  -- Positive margin for `B_min` to guarantee `bayesRisk > 0` on both laws
  have hNL_pos : (0 : ℝ) < (cssMult C P C.barLClass : ℝ) := by exact_mod_cast cssMult_barL_pos C P
  have hN0_pos : (0 : ℝ) < (cssMult C P C.zeroClass : ℝ) := by exact_mod_cast cssMult_zero_pos C P
  have hW0B_pos : 0 < (cssMult C P C.zeroClass : ℝ) * (1 - vB) ^ (C.halfDist + 1) := by
    have : 0 < 1 - vB := sub_pos.mpr hvB_lt1; positivity
  have hWLB_pos : 0 < (cssMult C P C.barLClass : ℝ) * vB * (1 - vB) ^ C.halfDist + κ * Q_ro C P K vB := by
    have : 0 < 1 - vB := sub_pos.mpr hvB_lt1
    have hQnn := Q_ro_nonneg C P K (le_of_lt hvB_lt1)
    nlinarith [mul_pos (mul_pos hNL_pos hvB_pos) (pow_pos this C.halfDist), mul_nonneg hκ0 hQnn]
  let η : ℝ := min (min (δ0 / 4) (min (a / 4) (b / 4)))
    (min (hW0B_pos.le.eq_or_lt.resolve_left (ne_of_lt hW0B_pos) |> fun _ =>
      ((cssMult C P C.zeroClass : ℝ) * (1 - vB) ^ (C.halfDist + 1)) / 2)
      (((cssMult C P C.barLClass : ℝ) * vB * (1 - vB) ^ C.halfDist + κ * Q_ro C P K vB) / 2))
  have hη_pos : 0 < η := by
    dsimp only [η]; positivity
  -- Uniform convergence across all `ℓ : C.LogicalClass`
  have hall_lim : ∀ᶠ j in atTop, ∀ ℓ : C.LogicalClass, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |rescaledNoisyWitness C P K (p j) v (q j) ℓ -
        (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
         else if ℓ = C.barLClass then
           (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist + κ * Q_ro C P K v
         else 0)| < η / 2 := by
    rw [Filter.eventually_all]
    intro ℓ
    exact noisy_witness_leading_limit C P hK hp_pos hp_zero hq_nn hq_zero hkap ℓ (η / 2) (by positivity)
  -- Continuity of Law A limit at `v = 0` (`p j → 0`)
  have hA_cont : ∀ᶠ j in atTop,
      |(cssMult C P C.zeroClass : ℝ) * (1 - p j) ^ (C.halfDist + 1) -
        (cssMult C P C.zeroClass : ℝ)| < η / 4 ∧
      |(cssMult C P C.barLClass : ℝ) * p j * (1 - p j) ^ C.halfDist + κ * Q_ro C P K (p j) -
        κ * Q_ro C P K 0| < η / 4 := by
    have h1 : Tendsto (fun j => (cssMult C P C.zeroClass : ℝ) * (1 - p j) ^ (C.halfDist + 1))
        atTop (𝓝 (cssMult C P C.zeroClass : ℝ)) := by
      have : Tendsto (fun j => (cssMult C P C.zeroClass : ℝ) * (1 - p j) ^ (C.halfDist + 1))
          atTop (𝓝 ((cssMult C P C.zeroClass : ℝ) * (1 - 0) ^ (C.halfDist + 1))) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.sub hp_zero).pow _)
      simpa using this
    have h2 : Tendsto (fun j => (cssMult C P C.barLClass : ℝ) * p j * (1 - p j) ^ C.halfDist +
        κ * Q_ro C P K (p j)) atTop (𝓝 (κ * Q_ro C P K 0)) := by
      have hQ_cont : Continuous (Q_ro C P K) := by
        unfold Q_ro; exact continuous_finsetSum _ fun _ _ => by fun_prop
      have hQ_t : Tendsto (fun j => Q_ro C P K (p j)) atTop (𝓝 (Q_ro C P K 0)) :=
        (hQ_cont.tendsto 0).comp hp_zero
      have ht : Tendsto (fun j => (cssMult C P C.barLClass : ℝ) * p j * (1 - p j) ^ C.halfDist +
          κ * Q_ro C P K (p j)) atTop
          (𝓝 ((cssMult C P C.barLClass : ℝ) * 0 * (1 - 0) ^ C.halfDist + κ * Q_ro C P K 0)) :=
        ((tendsto_const_nhds.mul hp_zero).mul ((tendsto_const_nhds.sub hp_zero).pow _)).add
          (tendsto_const_nhds.mul hQ_t)
      simpa using ht
    have hη4 : 0 < η / 4 := by linarith
    have he1 : ∀ᶠ j in atTop, |(cssMult C P C.zeroClass : ℝ) * (1 - p j) ^ (C.halfDist + 1) -
        (cssMult C P C.zeroClass : ℝ)| < η / 4 :=
      (tendsto_order.mp (by simpa using (h1.sub (tendsto_const_nhds (x := (cssMult C P C.zeroClass : ℝ)))).abs)).2 (η / 4) hη4
    have he2 : ∀ᶠ j in atTop, |(cssMult C P C.barLClass : ℝ) * p j * (1 - p j) ^ C.halfDist +
        κ * Q_ro C P K (p j) - κ * Q_ro C P K 0| < η / 4 :=
      (tendsto_order.mp (by simpa using (h2.sub (tendsto_const_nhds (x := κ * Q_ro C P K 0))).abs)).2 (η / 4) hη4
    exact he1.and he2
  have hp_small : ∀ᶠ j in atTop, ((K : ℝ) + 1) * p j ≤ 1 ∧ p j ≤ 1 := by
    have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) :=
      (tendsto_order.mp hp_zero).2 _ (by positivity)
    filter_upwards [h1] with j hj
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
    have hmul : p j * ((K : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hj
    exact ⟨by linarith, by nlinarith⟩
  have hq_lt1 : ∀ᶠ j in atTop, q j < 1 := (tendsto_order.mp hq_zero).2 1 (by norm_num)
  filter_upwards [hp_pos, hp_small, hq_nn, hq_lt1, hall_lim, hA_cont]
    with j hpj ⟨hpjK, hpj1⟩ hqj0 hqj1 hlim ⟨hA0, hAL⟩
  have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
  have hη_le_a4 : η ≤ a / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_le_b4 : η ≤ b / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hη_le_d4 : η ≤ δ0 / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  -- Strictly positive Bayes risk under Law A (`0 < W_A(y*, 0)` and `0 < W_A(y*, barL)` via boundary pair)
  have hWA_pos_0 : 0 < noisyJointMass C P K (p j) (p j) (q j) (noisyWitnessRecord C P K) C.zeroClass := by
    have h0 := hlim C.zeroClass (p j) ⟨le_of_lt hpj, hpj1⟩
    simp only [↓reduceIte] at h0
    have h1 := (abs_lt.mp h0).1
    have h2 := (abs_lt.mp hA0).1
    have hQnn : 0 ≤ κ * Q_ro C P K 0 := mul_nonneg hκ0 (le_of_lt hQ0_pos)
    have hpos : 0 < rescaledNoisyWitness C P K (p j) (p j) (q j) C.zeroClass := by
      dsimp only [a] at hη_le_a4; linarith
    unfold rescaledNoisyWitness at hpos
    exact (div_pos_iff_of_pos_right hpm1_pos).mp hpos
  have hWA_pos_L : 0 < noisyJointMass C P K (p j) (p j) (q j) (noisyWitnessRecord C P K) C.barLClass := by
    -- Explicit ideal-readout boundary trajectory in `leadSet` has strictly positive mass
    obtain ⟨hlead_card, hlead_adm⟩ := leadTraj_equiv_pairs C P hK C.barLClass
    have hlead_pos : 0 < (Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
        cssSyndromeRecord C Z = witnessRecord P K ∧
        cssTrajClass C (P.S₁ ∪ P.S₂) Z = some C.barLClass ∧
        trajWeight Z = C.halfDist + 1).card := by
      rw [hlead_card]; exact cssMult_barL_pos C P
    obtain ⟨Z1, hZ1_lead⟩ := Finset.card_pos.mp hlead_pos
    have hZ1_adm : isCSSDeadTimeTraj Z1 := hlead_adm Z1 hZ1_lead
    have hZ1_rec : cssSyndromeRecord C Z1 = witnessRecord P K := (Finset.mem_filter.mp hZ1_lead).2.1
    have hZ1_cls : cssTrajClass C (P.S₁ ∪ P.S₂) Z1 = some C.barLClass := (Finset.mem_filter.mp hZ1_lead).2.2.1
    have hcum := (cumSyndromeRecord_eq_noisyWitness_iff C P hK Z1).mpr hZ1_rec
    have hZ1_mem : Z1 ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
        C.syndrome (terminalErr Z) = noisyWitnessRecord C P K (Fin.last K) ∧
        cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) Z = some C.barLClass) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast := congrFun hcum (Fin.last K)
      rw [cumSyndromeRecord_last] at hlast
      exact ⟨hlast, by simpa [noisyRefCorr_witness] using hZ1_cls⟩
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK (p j) (p j) hZ1_adm
    have h1mv_pos : 0 < 1 - p j := by
      have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
      nlinarith
    have ha_pos' : 0 < 1 - ((K : ℝ) + 1) * p j + p j * p j := by nlinarith
    have hmp_pos : 0 < multiWordProb (p j) (cssDeadTimeRet K (p j)) Z1 := by
      rw [hex]; positivity
    have hro_pos : 0 < noisyReadoutProb (q j) (cumSyndromeRecord C Z1) (noisyWitnessRecord C P K) := by
      have hfl : interFlipCount (cumSyndromeRecord C Z1) (noisyWitnessRecord C P K) = 0 :=
        (interFlipCount_eq_zero_iff _ _).mpr fun t => by rw [hcum]
      unfold noisyReadoutProb
      rw [if_pos (by rw [hcum]), hfl, pow_zero, one_mul]
      exact pow_pos (sub_pos.mpr hqj1) _
    have hterm_pos : 0 < multiWordProb (p j) (cssDeadTimeRet K (p j)) Z1 *
        noisyReadoutProb (q j) (cumSyndromeRecord C Z1) (noisyWitnessRecord C P K) :=
      mul_pos hmp_pos hro_pos
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun Z _ =>
      mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK (le_of_lt hpj) hpj1 Z)
        (noisyReadoutProb_nonneg hqj0 (le_of_lt hqj1) _ _)) hZ1_mem)
  have hRA_pos : 0 < bayesRisk (noisyJointMass C P K (p j) (p j) (q j)) :=
    bayesRisk_pos_of_two_pos_classes
      (noisyJointMass_nonneg C P hK (le_of_lt hpj) hpjK (le_of_lt hpj) hpj1 hqj0 (le_of_lt hqj1))
      C.barLClass_ne_zeroClass.symm hWA_pos_0 hWA_pos_L
  -- Strictly positive Bayes risk under Law B
  have hWB_pos_0 : 0 < noisyJointMass C P K (p j) vB (q j) (noisyWitnessRecord C P K) C.zeroClass := by
    have h0 := hlim C.zeroClass vB ⟨le_of_lt hvB_pos, le_of_lt hvB_lt1⟩
    simp only [↓reduceIte] at h0
    have hη_le : η ≤ ((cssMult C P C.zeroClass : ℝ) * (1 - vB) ^ (C.halfDist + 1)) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hpos : 0 < rescaledNoisyWitness C P K (p j) vB (q j) C.zeroClass := by
      linarith [(abs_lt.mp h0).1]
    exact (div_pos_iff_of_pos_right hpm1_pos).mp hpos
  have hWB_pos_L : 0 < noisyJointMass C P K (p j) vB (q j) (noisyWitnessRecord C P K) C.barLClass := by
    have hL := hlim C.barLClass vB ⟨le_of_lt hvB_pos, le_of_lt hvB_lt1⟩
    simp only [C.barLClass_ne_zeroClass, ↓reduceIte] at hL
    have hη_le : η ≤ ((cssMult C P C.barLClass : ℝ) * vB * (1 - vB) ^ C.halfDist + κ * Q_ro C P K vB) / 2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos : 0 < rescaledNoisyWitness C P K (p j) vB (q j) C.barLClass := by
      linarith [(abs_lt.mp hL).1]
    exact (div_pos_iff_of_pos_right hpm1_pos).mp hpos
  have hRB_pos : 0 < bayesRisk (noisyJointMass C P K (p j) vB (q j)) :=
    bayesRisk_pos_of_two_pos_classes
      (noisyJointMass_nonneg C P hK (le_of_lt hpj) hpjK (le_of_lt hvB_pos) (le_of_lt hvB_lt1) hqj0 (le_of_lt hqj1))
      C.barLClass_ne_zeroClass.symm hWB_pos_0 hWB_pos_L
  -- Witness margins `(a - 2η) p^{m+1}` and `(b - 2η) p^{m+1}`
  let a' : ℝ := a - 2 * η
  let b' : ℝ := b - 2 * η
  have ha'_pos : 0 < a' := by dsimp only [a']; linarith
  have hb'_pos : 0 < b' := by dsimp only [b']; linarith
  have hA_gap : ∀ ℓ : C.LogicalClass, ℓ ≠ C.zeroClass →
      a' * p j ^ (C.halfDist + 1) ≤
        maxClassMass (noisyJointMass C P K (p j) (p j) (q j)) (noisyWitnessRecord C P K) -
        noisyJointMass C P K (p j) (p j) (q j) (noisyWitnessRecord C P K) ℓ := by
    intro ℓ hℓ0
    have h0 := hlim C.zeroClass (p j) ⟨le_of_lt hpj, hpj1⟩
    simp only [↓reduceIte] at h0
    have hℓ := hlim ℓ (p j) ⟨le_of_lt hpj, hpj1⟩
    have hle_max := le_maxClassMass (noisyJointMass C P K (p j) (p j) (q j)) (noisyWitnessRecord C P K) C.zeroClass
    have hsub_ge : a' ≤ rescaledNoisyWitness C P K (p j) (p j) (q j) C.zeroClass -
        rescaledNoisyWitness C P K (p j) (p j) (q j) ℓ := by
      by_cases hℓb : ℓ = C.barLClass
      · simp only [if_neg hℓ0, if_pos hℓb] at hℓ
        have h0_lo := (abs_lt.mp h0).1
        have hℓ_hi := (abs_lt.mp hℓ).2
        have hA0_lo := (abs_lt.mp hA0).1
        have hAL_hi := (abs_lt.mp hAL).2
        dsimp only [a', a]; linarith
      · simp only [hℓ0, hℓb, ↓reduceIte] at hℓ
        have := (abs_lt.mp h0).1; have := (abs_lt.mp hℓ).2
        have := (abs_lt.mp hA0).1
        have hQnn : 0 ≤ κ * Q_ro C P K 0 := mul_nonneg hκ0 (le_of_lt hQ0_pos)
        dsimp only [a', a]; linarith
    have hmul : a' * p j ^ (C.halfDist + 1) ≤
        noisyJointMass C P K (p j) (p j) (q j) (noisyWitnessRecord C P K) C.zeroClass -
        noisyJointMass C P K (p j) (p j) (q j) (noisyWitnessRecord C P K) ℓ := by
      unfold rescaledNoisyWitness at hsub_ge
      rw [← sub_div, le_div_iff₀ hpm1_pos] at hsub_ge
      exact hsub_ge
    linarith
  have hB_gap :
      b' * p j ^ (C.halfDist + 1) ≤
        maxClassMass (noisyJointMass C P K (p j) vB (q j)) (noisyWitnessRecord C P K) -
        noisyJointMass C P K (p j) vB (q j) (noisyWitnessRecord C P K) C.zeroClass := by
    have h0 := hlim C.zeroClass vB ⟨le_of_lt hvB_pos, le_of_lt hvB_lt1⟩
    simp only [↓reduceIte] at h0
    have hL := hlim C.barLClass vB ⟨le_of_lt hvB_pos, le_of_lt hvB_lt1⟩
    simp only [C.barLClass_ne_zeroClass, ↓reduceIte] at hL
    have hle_max := le_maxClassMass (noisyJointMass C P K (p j) vB (q j)) (noisyWitnessRecord C P K) C.barLClass
    have hsub_ge : b' ≤ rescaledNoisyWitness C P K (p j) vB (q j) C.barLClass -
        rescaledNoisyWitness C P K (p j) vB (q j) C.zeroClass := by
      have := (abs_lt.mp h0).2; have := (abs_lt.mp hL).1
      dsimp only [b', b, noisyLimitingMargin]; linarith
    have hmul : b' * p j ^ (C.halfDist + 1) ≤
        noisyJointMass C P K (p j) vB (q j) (noisyWitnessRecord C P K) C.barLClass -
        noisyJointMass C P K (p j) vB (q j) (noisyWitnessRecord C P K) C.zeroClass := by
      unfold rescaledNoisyWitness at hsub_ge
      rw [← sub_div, le_div_iff₀ hpm1_pos] at hsub_ge
      exact hsub_ge
    linarith
  -- Uniform Bayes-risk upper bounds `R_h* ≤ B p^{m+1}`
  have hRA_ub : bayesRisk (noisyJointMass C P K (p j) (p j) (q j)) ≤ B * p j ^ (C.halfDist + 1) :=
    noisy_terminal_bayesRisk_le_union C P hK (le_of_lt hpj) hpjK (le_of_lt hpj) hpj1 hqj0 (le_of_lt hqj1)
  have hRB_ub : bayesRisk (noisyJointMass C P K (p j) vB (q j)) ≤ B * p j ^ (C.halfDist + 1) :=
    noisy_terminal_bayesRisk_le_union C P hK (le_of_lt hpj) hpjK (le_of_lt hvB_pos) (le_of_lt hvB_lt1) hqj0 (le_of_lt hqj1)
  refine ⟨hRA_pos, hRB_pos, ?_⟩
  intro δ
  have habs := minimax_single_record_two_law
    (noisyJointMass C P K (p j) (p j) (q j)) (noisyJointMass C P K (p j) vB (q j))
    (noisyWitnessRecord C P K) C.zeroClass
    (mul_pos ha'_pos hpm1_pos) (mul_pos hb'_pos hpm1_pos) hA_gap hB_gap δ
  have hdiv_ge :
      a' * b' / ((a' + b') * B) ≤
        max ((risk (noisyJointMass C P K (p j) (p j) (q j)) δ -
              bayesRisk (noisyJointMass C P K (p j) (p j) (q j))) /
              bayesRisk (noisyJointMass C P K (p j) (p j) (q j)))
            ((risk (noisyJointMass C P K (p j) vB (q j)) δ -
              bayesRisk (noisyJointMass C P K (p j) vB (q j))) /
              bayesRisk (noisyJointMass C P K (p j) vB (q j))) := by
    have hrat_eq :
        a' * b' / ((a' + b') * B) =
        ((a' * p j ^ (C.halfDist + 1)) * (b' * p j ^ (C.halfDist + 1)) /
          (a' * p j ^ (C.halfDist + 1) + b' * p j ^ (C.halfDist + 1))) /
        (B * p j ^ (C.halfDist + 1)) := by
      field_simp [ne_of_gt hpm1_pos, ne_of_gt hB_pos, ne_of_gt (add_pos ha'_pos hb'_pos)]
    rw [hrat_eq]
    have hmax_div :
        max (risk (noisyJointMass C P K (p j) (p j) (q j)) δ -
              bayesRisk (noisyJointMass C P K (p j) (p j) (q j)))
            (risk (noisyJointMass C P K (p j) vB (q j)) δ -
              bayesRisk (noisyJointMass C P K (p j) vB (q j))) / (B * p j ^ (C.halfDist + 1)) ≤
        max ((risk (noisyJointMass C P K (p j) (p j) (q j)) δ -
              bayesRisk (noisyJointMass C P K (p j) (p j) (q j))) /
              bayesRisk (noisyJointMass C P K (p j) (p j) (q j)))
            ((risk (noisyJointMass C P K (p j) vB (q j)) δ -
              bayesRisk (noisyJointMass C P K (p j) vB (q j))) /
              bayesRisk (noisyJointMass C P K (p j) vB (q j))) := by
      have hden_pos : 0 < B * p j ^ (C.halfDist + 1) := mul_pos hB_pos hpm1_pos
      rw [div_le_iff₀ hden_pos, max_le_iff]
      constructor
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hden_pos))
        rw [div_mul_eq_mul_div, le_div_iff₀ hRA_pos]
        exact mul_le_mul_of_nonneg_left hRA_ub (sub_nonneg.mpr (bayesRisk_le_risk _ δ))
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hden_pos))
        rw [div_mul_eq_mul_div, le_div_iff₀ hRB_pos]
        exact mul_le_mul_of_nonneg_left hRB_ub (sub_nonneg.mpr (bayesRisk_le_risk _ δ))
    exact le_trans (div_le_div_of_nonneg_right habs (le_of_lt (mul_pos hB_pos hpm1_pos))) hmax_div
  have hdist : dist (a', b') (a, b) < δ0 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |a' - a| = 2 * η := by dsimp only [a']; rw [show a - 2 * η - a = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    have h2 : |b' - b| = 2 * η := by dsimp only [b']; rw [show b - 2 * η - b = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h1, h2, max_self]; linarith
  have hclose := Real.dist_eq _ _ ▸ hδ0 hdist
  linarith [(abs_lt.mp hclose).1]

/-! ### 6. Corollary S3 — Joint scaling dichotomy & fixed-`q` global disappearance -/

/-- **Corollary S3(i) — Universal sufficient scaling `q^K = o(p)`**:
since `μ_min ≥ 1`, whenever `q_j → 0⁺` and `q_j^K / p_j → 0` (including every proportional ray
`q_j = c p_j`), we have `q_j^{K μ_min} / p_j → 0 < κ_c`, so Theorem S6 applies with `κ = 0`. -/
theorem corollary_S3_universal_scaling {K : ℕ}
    {p q : ℕ → ℝ}
    (hp_pos : ∀ᶠ j in atTop, 0 < p j)
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j)
    (hq_zero : Tendsto q atTop (𝓝 0))
    (hqK_o_p : Tendsto (fun j => q j ^ K / p j) atTop (𝓝 0)) :
    Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 0) := by
  have hmu := muMin_ge_one C P
  have hq_le1 : ∀ᶠ j in atTop, q j ≤ 1 :=
    ((tendsto_order.mp hq_zero).2 1 (by norm_num)).mono fun _ h => le_of_lt h
  refine squeeze_zero' ?_ ?_ hqK_o_p
  · filter_upwards [hp_pos, hq_nn] with j hpj hqj; positivity
  · filter_upwards [hp_pos, hq_nn, hq_le1] with j hpj hqj0 hqj1
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpj)
    exact pow_le_pow_of_le_one hqj0 hqj1 (Nat.le_mul_of_pos_right K (by omega))

/-- **Corollary S3(ii) — Supercritical witness disappearance**:
along any sequence `(p_j, q_j) → (0⁺, 0⁺)` with `q_j^{K μ_min} / p_j → κ > κ_c(C, Lbar, K)`
(or more generally whenever `q_j^{K μ_min} / p_j ≥ κ' > κ_c`), for every `ε ∈ (0, 1)`, all
sufficiently large `j`, and all `v ∈ [0, 1 - ε]`, the minimum-weight terminal class `ℓ(Lbar)`
strictly dominates every other class on `σ̃*`, eliminating the witness decision reversal. -/
theorem corollary_S3_supercritical_witness_disappearance {K : ℕ} (hK : 2 ≤ K)
    {p q : ℕ → ℝ} {κ' : ℝ} (hκ'_gt : kappaCrit C P K < κ')
    (hp_pos : ∀ᶠ j in atTop, 0 < p j)
    (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j)
    (hq_zero : Tendsto q atTop (𝓝 0))
    (hsuper : ∀ᶠ j in atTop, κ' ≤ q j ^ (K * muMin C P) / p j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) (1 - ε), ∀ ℓ : C.LogicalClass, ℓ ≠ C.barLClass →
      noisyJointMass C P K (p j) v (q j) (noisyWitnessRecord C P K) ℓ <
        noisyJointMass C P K (p j) v (q j) (noisyWitnessRecord C P K) C.barLClass := by
  classical
  -- Margin gap `Δ := (κ' Q_ro(0) - N_0) * ε^{m+1} > 0`
  have hQ0_pos := Q_ro_zero_pos C P hK
  have hgap_pos : 0 < κ' * Q_ro C P K 0 - (cssMult C P C.zeroClass : ℝ) := by
    have h := (div_lt_iff₀ hQ0_pos).mp hκ'_gt
    linarith
  let Δ : ℝ := (κ' * Q_ro C P K 0 - (cssMult C P C.zeroClass : ℝ)) * ε ^ (C.halfDist + 1)
  have hΔ_pos : 0 < Δ := mul_pos hgap_pos (pow_pos hε0 _)
  -- For `ℓ ≠ barLClass`, `S_m_min = ∅` and every weight-`m` trajectory lies in class `barLClass`!
  -- So `noisyJointMass ... ℓ / p^{m+1}` is bounded uniformly by `N_0 (1 - v)^{m+1} + o(1)`!
  -- Wait: use exact comparison directly on `S_m_min` for `barLClass` and `T_all` for `ℓ ≠ barLClass`!
  have hbound_other : ∀ ℓ : C.LogicalClass, ℓ ≠ C.barLClass →
      ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) (1 - ε),
        rescaledNoisyWitness C P K (p j) v (q j) ℓ <
          (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) else 0) +
            Δ / 4 := by
    intro ℓ hℓb
    obtain ⟨M_id, _, hM_id_all⟩ := cssWitnessMass_uniform_expansion C P hK
    let yStar := noisyWitnessRecord C P K
    let T_ℓ := Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
      C.syndrome (terminalErr Z) = C.syndrome P.R ∧ cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ
    let S_id := T_ℓ.filter fun Z => interFlipCount (cumSyndromeRecord C Z) yStar = 0
    let S_noisy := T_ℓ.filter fun Z => interFlipCount (cumSyndromeRecord C Z) yStar ≠ 0
    -- Every admissible `Z ∈ S_noisy` has `trajWeight Z ≥ m + 1` (since weight-`m` lies in `barLClass`)!
    have hS_noisy_ge : ∀ Z ∈ S_noisy, isCSSDeadTimeTraj Z → C.halfDist + 1 ≤ trajWeight Z := by
      intro Z hZ hadm
      simp only [S_noisy, T_ℓ, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
      have hge := le_trans (card_ge_halfDist_of_syndrome_R C P hZ.1.1) (card_terminalErr_le_trajWeight hK hadm)
      rcases lt_or_eq_of_le hge with hgt | heq
      · exact hgt
      · exfalso
        have hcls := (weightM_traj_structure C P hK hadm heq.symm hZ.1.1).2.2.2.1
        rw [noisyRefCorr_witness] at hcls
        exact hℓb (Option.some.inj (hZ.1.2.symm.trans hcls))
    have hS_id_eq : ∀ p' v' q' : ℝ,
        (∑ Z ∈ S_id, multiWordProb p' (cssDeadTimeRet K v') Z *
          noisyReadoutProb q' (cumSyndromeRecord C Z) yStar) =
        (1 - q') ^ (K * r) * cssWitnessMass C P K p' v' ℓ := by
      intro p' v' q'
      have hset : S_id = Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
          cssSyndromeRecord C Z = witnessRecord P K ∧ cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ) := by
        ext Z
        simp only [S_id, T_ℓ, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hsyn, hcls⟩, hfl⟩
          refine ⟨(cumSyndromeRecord_eq_noisyWitness_iff C P hK Z).mp ?_, hcls⟩
          funext t
          by_cases ht : t = Fin.last K
          · subst ht; rw [cumSyndromeRecord_last, noisyWitnessRecord_last, hsyn]
          · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
            exact (interFlipCount_eq_zero_iff _ _).mp hfl t'
        · rintro ⟨hinc, hcls⟩
          have hcum := (cumSyndromeRecord_eq_noisyWitness_iff C P hK Z).mpr hinc
          refine ⟨⟨?_, hcls⟩, (interFlipCount_eq_zero_iff _ _).mpr fun t => by rw [hcum]⟩
          have hL := congrFun hcum (Fin.last K); rwa [cumSyndromeRecord_last, noisyWitnessRecord_last] at hL
      rw [hset, cssWitnessMass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z hZ => ?_
      have hcum := (cumSyndromeRecord_eq_noisyWitness_iff C P hK Z).mpr (Finset.mem_filter.mp hZ).2.1
      have hfl : interFlipCount (cumSyndromeRecord C Z) yStar = 0 :=
        (interFlipCount_eq_zero_iff _ _).mpr fun t => by rw [hcum]
      unfold noisyReadoutProb
      rw [if_pos (by rw [hcum]), hfl, pow_zero, one_mul, Nat.sub_zero, mul_comm]
    have hp_sm : ∀ᶠ j in atTop, p j < 1 / (2 * ((K : ℝ) + 1)) :=
      (tendsto_order.mp hp_zero).2 _ (by positivity)
    have hq_le1 : ∀ᶠ j in atTop, q j ≤ 1 :=
      ((tendsto_order.mp hq_zero).2 1 (by norm_num)).mono fun _ h => le_of_lt h
    have hsmall : ∀ᶠ j in atTop, M_id * p j + (S_noisy.card : ℝ) * (p j + q j) < Δ / 4 := by
      have ht : Tendsto (fun j => M_id * p j + (S_noisy.card : ℝ) * (p j + q j)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hp_zero).add (tendsto_const_nhds.mul (hp_zero.add hq_zero))
      exact (tendsto_order.mp ht).2 (Δ / 4) (by positivity)
    filter_upwards [hp_pos, hp_sm, hq_nn, hq_le1, hsmall] with j hpj hpjsm hqj0 hqj1 hsm
    intro v hv
    have hv1 : v ≤ 1 := by linarith [hv.2]
    have hpjK : ((K : ℝ) + 1) * p j ≤ 1 := by
      have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))).mp hpjsm; linarith
    have hpj1 : p j ≤ 1 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
      nlinarith
    have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
    have hsplit : noisyJointMass C P K (p j) v (q j) yStar ℓ =
        (1 - q j) ^ (K * r) * cssWitnessMass C P K (p j) v ℓ +
        ∑ Z ∈ S_noisy, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar := by
      unfold noisyJointMass
      have hTeq : (Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
          C.syndrome (terminalErr Z) = yStar (Fin.last K) ∧
          cssTrajClass C (noisyRefCorr C P K yStar) Z = some ℓ) = T_ℓ := by
        ext Z; simp [T_ℓ, yStar, noisyWitnessRecord_last, noisyRefCorr_witness]
      rw [hTeq, ← hS_id_eq]
      exact (Finset.sum_filter_add_sum_filter_not T_ℓ
        (fun Z => interFlipCount (cumSyndromeRecord C Z) yStar = 0) _).symm
    have h1 : (1 - q j) ^ (K * r) * cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1) ≤
        (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) else 0) +
          M_id * p j := by
      have hid := hM_id_all (p j) v (le_of_lt hpj) hpjK hv.1 hv1
      have hmass_nn : 0 ≤ cssWitnessMass C P K (p j) v ℓ :=
        Finset.sum_nonneg fun Z _ => multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK hv.1 hv1 Z
      have hqle : (1 - q j) ^ (K * r) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith)
      have hle_id : (1 - q j) ^ (K * r) * cssWitnessMass C P K (p j) v ℓ ≤ cssWitnessMass C P K (p j) v ℓ :=
        mul_le_of_le_one_left hmass_nn hqle
      have hdiv_le : cssWitnessMass C P K (p j) v ℓ / p j ^ (C.halfDist + 1) ≤
          (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) else 0) +
            M_id * p j := by
        rw [div_le_iff₀ hpm1_pos]
        by_cases h0 : ℓ = C.zeroClass
        · subst h0; simp only [↓reduceIte]
          have h1 := (abs_le.mp hid.1).2
          have h2 : M_id * p j * p j ^ (C.halfDist + 1) = M_id * p j ^ (C.halfDist + 2) := by rw [pow_succ]; ring
          have h3 : (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) * p j ^ (C.halfDist + 1) =
              (cssMult C P C.zeroClass : ℝ) * p j ^ (C.halfDist + 1) * (1 - v) ^ (C.halfDist + 1) := by ring
          linarith
        · simp only [h0, ↓reduceIte, zero_add]
          have ho := (hid.2.2 ℓ h0 hℓb).2
          have h2 : M_id * p j * p j ^ (C.halfDist + 1) = M_id * p j ^ (C.halfDist + 2) := by rw [pow_succ]; ring
          linarith
      exact le_trans (div_le_div_of_nonneg_right hle_id (le_of_lt hpm1_pos)) hdiv_le
    have h2 : (∑ Z ∈ S_noisy, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1) ≤
        (S_noisy.card : ℝ) * (p j + q j) := by
      rw [Finset.sum_div]
      calc ∑ Z ∈ S_noisy, (multiWordProb (p j) (cssDeadTimeRet K v) Z *
              noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1)
          ≤ ∑ _Z ∈ S_noisy, (p j + q j) := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            by_cases hadm : isCSSDeadTimeTraj Z
            · have hge := hS_noisy_ge Z hZ hadm
              have hfl_ne := (Finset.mem_filter.mp hZ).2
              have hfl1 : 1 ≤ interFlipCount (cumSyndromeRecord C Z) yStar := by omega
              have hmw := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hpj) hpjK hv.1 hv1 Z
              have hpw : p j ^ trajWeight Z ≤ p j ^ (C.halfDist + 1) :=
                pow_le_pow_of_le_one (le_of_lt hpj) hpj1 hge
              have hro_q : noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar ≤ q j := by
                unfold noisyReadoutProb; split_ifs
                · have h1 := pow_le_pow_of_le_one hqj0 hqj1 hfl1; rw [pow_one] at h1
                  exact le_trans (mul_le_of_le_one_right (pow_nonneg hqj0 _)
                    (pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith))) h1
                · exact hqj0
              have hnum : multiWordProb (p j) (cssDeadTimeRet K v) Z *
                  noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar ≤ p j ^ (C.halfDist + 1) * q j :=
                mul_le_mul (le_trans hmw hpw) hro_q (noisyReadoutProb_nonneg hqj0 hqj1 _ _) (le_of_lt hpm1_pos)
              calc (multiWordProb (p j) (cssDeadTimeRet K v) Z *
                    noisyReadoutProb (q j) (cumSyndromeRecord C Z) yStar) / p j ^ (C.halfDist + 1)
                  ≤ (p j ^ (C.halfDist + 1) * q j) / p j ^ (C.halfDist + 1) :=
                    div_le_div_of_nonneg_right hnum (le_of_lt hpm1_pos)
                _ = q j := mul_div_cancel_left₀ _ (ne_of_gt hpm1_pos)
                _ ≤ p j + q j := by linarith
            · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK (p j) v hadm, zero_mul, zero_div]
              linarith
        _ = (S_noisy.card : ℝ) * (p j + q j) := by rw [Finset.sum_const, nsmul_eq_mul]
    unfold rescaledNoisyWitness
    rw [hsplit, add_div]
    linarith
  have hall_other : ∀ᶠ j in atTop, ∀ ℓ : C.LogicalClass, ℓ ≠ C.barLClass →
      ∀ v ∈ Set.Icc (0 : ℝ) (1 - ε),
        rescaledNoisyWitness C P K (p j) v (q j) ℓ <
          (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) else 0) +
            Δ / 4 := by
    rw [Filter.eventually_all]
    intro ℓ
    by_cases hℓ : ℓ = C.barLClass
    · exact Eventually.of_forall fun _ h => absurd hℓ h
    · exact (hbound_other ℓ hℓ).mono fun j hj _ => hj
  -- Lower bound on `rescaledNoisyWitness ... barLClass` via `weightMMinChains`!
  have hbar_lb : ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) (1 - ε),
      (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) + Δ / 2 <
        rescaledNoisyWitness C P K (p j) v (q j) C.barLClass := by
    have hfac_tend : Tendsto (fun j =>
        (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist) * (1 - q j) ^ (K * r - K * muMin C P))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun j => (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := ((K : ℝ) + 1))).mul hp_zero)).pow (n - C.halfDist)
      have h2 : Tendsto (fun j => (1 - q j) ^ (K * r - K * muMin C P)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).pow (K * r - K * muMin C P)
      simpa using h1.mul h2
    have hκ'_pos : 0 < κ' := lt_trans (kappaCrit_pos C P hK) hκ'_gt
    let c_fac : ℝ := ((cssMult C P C.zeroClass : ℝ) + (κ' * Q_ro C P K 0 - (cssMult C P C.zeroClass : ℝ)) * (3 / 4)) /
      (κ' * Q_ro C P K 0)
    have hc_fac_lt1 : c_fac < 1 := by
      dsimp only [c_fac]
      rw [div_lt_one (mul_pos hκ'_pos hQ0_pos)]
      linarith
    have hfac_gt : ∀ᶠ j in atTop, c_fac <
        (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist) * (1 - q j) ^ (K * r - K * muMin C P) :=
      (tendsto_order.mp hfac_tend).1 c_fac hc_fac_lt1
    have hp_sm : ∀ᶠ j in atTop, ((K : ℝ) + 1) * p j ≤ 1 := by
      have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
      filter_upwards [h1] with j hj
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj; linarith
    have hq_le1 : ∀ᶠ j in atTop, q j ≤ 1 :=
      ((tendsto_order.mp hq_zero).2 1 (by norm_num)).mono fun _ h => le_of_lt h
    filter_upwards [hp_pos, hp_sm, hq_nn, hq_le1, hsuper, hfac_gt]
      with j hpj hpjK hqj0 hqj1 hsup hfac
    intro v hv
    have hv1 : v ≤ 1 := by linarith [hv.2]
    have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
    -- `weightMMinChains` is a subset of the `barLClass` trajectories contributing to `noisyJointMass`
    have hsub : weightMMinChains C P K ⊆ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
        C.syndrome (terminalErr Z) = noisyWitnessRecord C P K (Fin.last K) ∧
        cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) Z = some C.barLClass) := by
      intro Z hZ
      simp only [weightMMinChains, Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
      rcases hZ with ⟨hadm, hw, hsyn, _⟩
      exact ⟨by rw [noisyWitnessRecord_last, hsyn],
        (weightM_traj_structure C P hK hadm hw hsyn).2.2.2.1⟩
    have hlb1 : (∑ Z ∈ weightMMinChains C P K, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) (noisyWitnessRecord C P K)) /
          p j ^ (C.halfDist + 1) ≤
        rescaledNoisyWitness C P K (p j) v (q j) C.barLClass := by
      unfold rescaledNoisyWitness noisyJointMass
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hpm1_pos)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Z _ _ =>
        mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK hv.1 hv1 Z)
          (noisyReadoutProb_nonneg hqj0 hqj1 _ _)
    have hval : (∑ Z ∈ weightMMinChains C P K, multiWordProb (p j) (cssDeadTimeRet K v) Z *
          noisyReadoutProb (q j) (cumSyndromeRecord C Z) (noisyWitnessRecord C P K)) /
          p j ^ (C.halfDist + 1) =
        (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist) *
          (1 - q j) ^ (K * r - K * muMin C P) *
          (q j ^ (K * muMin C P) / p j) * Q_ro C P K v := by
      have hterm : ∀ Z ∈ weightMMinChains C P K,
          multiWordProb (p j) (cssDeadTimeRet K v) Z *
            noisyReadoutProb (q j) (cumSyndromeRecord C Z) (noisyWitnessRecord C P K) =
          p j ^ C.halfDist * (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist) *
            (q j ^ (K * muMin C P) * (1 - q j) ^ (K * r - K * muMin C P)) * (1 - v) ^ bdCount Z := by
        intro Z hZ
        simp only [weightMMinChains, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
        rcases hZ with ⟨hadm, hw, hsyn, hfl⟩
        have hstr := weightM_traj_structure C P hK hadm hw hsyn
        obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK (p j) v hadm
        have hsd : (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card = bdCount Z := by
          have hdisj : Disjoint (roundSupp Z 0) (roundSupp Z (Fin.last K)) :=
            Finset.disjoint_iff_inter_eq_empty.mpr hstr.2.1
          rw [symmDiff_eq_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj]; rfl
        unfold noisyReadoutProb
        have htr : (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card +
            ∑ t ∈ interiorRounds K, (roundSupp Z t).card = C.halfDist := hw
        rw [hex, htr, hstr.2.1, Finset.card_empty, pow_zero, mul_one, hsd,
          if_pos (by rw [cumSyndromeRecord_last, noisyWitnessRecord_last, hsyn]), hfl]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      unfold Q_ro
      rw [pow_succ]; field_simp [ne_of_gt hpj]
    have hB_ge : (1 - ((K : ℝ) + 1) * p j) ^ (n - C.halfDist) ≤
        (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist) :=
      pow_le_pow_left₀ (by linarith) (by nlinarith [hv.1]) _
    have hQ_ge := Q_ro_ge_Q_ro_zero_mul C P hK hv.1 hv1
    have h1mv_ge_eps : ε ^ (C.halfDist + 1) ≤ (1 - v) ^ (C.halfDist + 1) :=
      pow_le_pow_left₀ (le_of_lt hε0) (by linarith [hv.2]) _
    have hc_mul : c_fac * (κ' * Q_ro C P K 0) =
        (cssMult C P C.zeroClass : ℝ) + (κ' * Q_ro C P K 0 - (cssMult C P C.zeroClass : ℝ)) * (3 / 4) := by
      dsimp only [c_fac]; field_simp [ne_of_gt (mul_pos hκ'_pos hQ0_pos)]
    have hfac_pos : 0 < c_fac := by
      dsimp only [c_fac]; positivity
    have hchain : c_fac * (κ' * Q_ro C P K 0) * (1 - v) ^ (C.halfDist + 1) <
        (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist) *
          (1 - q j) ^ (K * r - K * muMin C P) *
          (q j ^ (K * muMin C P) / p j) * Q_ro C P K v := by
      have h1 : c_fac < (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist) *
          (1 - q j) ^ (K * r - K * muMin C P) :=
        lt_of_lt_of_le hfac (mul_le_mul_of_nonneg_right hB_ge (pow_nonneg (sub_nonneg.mpr hqj1) _))
      have h2 : κ' * (Q_ro C P K 0 * (1 - v) ^ (C.halfDist + 1)) ≤
          (q j ^ (K * muMin C P) / p j) * Q_ro C P K v :=
        mul_le_mul hsup hQ_ge (by positivity) (le_of_lt (lt_of_lt_of_le hκ'_pos hsup))
      have hpos2 : 0 < κ' * (Q_ro C P K 0 * (1 - v) ^ (C.halfDist + 1)) := by
        have : 0 < 1 - v := by linarith [hv.2]
        positivity
      calc c_fac * (κ' * Q_ro C P K 0) * (1 - v) ^ (C.halfDist + 1)
          = c_fac * (κ' * (Q_ro C P K 0 * (1 - v) ^ (C.halfDist + 1))) := by ring
        _ < ((1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist) *
              (1 - q j) ^ (K * r - K * muMin C P)) *
              (κ' * (Q_ro C P K 0 * (1 - v) ^ (C.halfDist + 1))) :=
            mul_lt_mul_of_pos_right h1 hpos2
        _ ≤ ((1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist) *
              (1 - q j) ^ (K * r - K * muMin C P)) *
              ((q j ^ (K * muMin C P) / p j) * Q_ro C P K v) :=
            mul_le_mul_of_nonneg_left h2 (by
              have : 0 ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) := by nlinarith [hv.1]
              positivity)
        _ = (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - C.halfDist) *
              (1 - q j) ^ (K * r - K * muMin C P) *
              (q j ^ (K * muMin C P) / p j) * Q_ro C P K v := by ring
    have hfinal : (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) + Δ / 2 <
        c_fac * (κ' * Q_ro C P K 0) * (1 - v) ^ (C.halfDist + 1) := by
      rw [hc_mul]
      dsimp only [Δ]
      nlinarith
    rw [← hval] at hchain
    linarith
  filter_upwards [hp_pos, hall_other, hbar_lb] with j hpj hoth hlb
  intro v hv ℓ hℓb
  have hpm1_pos : 0 < p j ^ (C.halfDist + 1) := pow_pos hpj _
  have h1 := hoth ℓ hℓb v hv
  have h2 := hlb v hv
  have h3 : rescaledNoisyWitness C P K (p j) v (q j) ℓ <
      rescaledNoisyWitness C P K (p j) v (q j) C.barLClass := by
    by_cases h0 : ℓ = C.zeroClass
    · simp only [if_pos h0] at h1; linarith only [h1, h2, hΔ_pos]
    · simp only [if_neg h0] at h1
      have h1mv_nn : 0 ≤ 1 - v := by linarith only [hv.2, hε0]
      have hnn : 0 ≤ (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1) := by positivity
      linarith only [h1, h2, hΔ_pos, hnn]
  unfold rescaledNoisyWitness at h3
  exact (div_lt_div_iff_of_pos_right hpm1_pos).mp h3

/-- **Corollary S3(iii) — Global disappearance at fixed intermediate readout noise**:
for any single-logical (`Fintype.card C.LogicalClass = 2`) odd-distance CSS code whose
`X`-stabilizers all have even weight, fixed intermediate readout noise `q ∈ (0, 1/2)`, and fixed
`v_B ∈ (0, 1)`, there exists `p₀ > 0` such that for all `0 < p < p₀`, a single deterministic
terminal decoder `δ_term` is simultaneously Bayes-optimal under BOTH Law A (`v_A = p`) and Law B
(`v_B`) across ALL `2^{r(K+1)}` syndrome records, so the unconditional minimax excess risk vanishes
identically. -/
theorem corollary_S3_fixed_q_global_disappearance {K : ℕ} (hK : 2 ≤ K)
    (hSingle : Fintype.card C.LogicalClass = 2)
    (hEven : ∀ s ∈ C.stabX, s.card % 2 = 0)
    {q vB : ℝ} (hq0 : 0 < q) (hq_half : q < 1 / 2)
    (hvB0 : 0 < vB) (hvB1 : vB < 1) :
    ∃ p₀ > 0, ∀ p : ℝ, 0 < p → p < p₀ →
      ∃ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
        risk (noisyJointMass C P K p p q) δ = bayesRisk (noisyJointMass C P K p p q) ∧
        risk (noisyJointMass C P K p vB q) δ = bayesRisk (noisyJointMass C P K p vB q) := by
  classical
  -- Because `k = 1`, `C.LogicalClass = {zeroClass, barLClass}`
  have htwo_classes : ∀ ℓ : C.LogicalClass, ℓ = C.zeroClass ∨ ℓ = C.barLClass := by
    have hpair : ({C.zeroClass, C.barLClass} : Finset C.LogicalClass).card = 2 :=
      Finset.card_pair C.barLClass_ne_zeroClass.symm
    have huniv : ({C.zeroClass, C.barLClass} : Finset C.LogicalClass) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hpair, hSingle])
    intro ℓ
    have hmem : ℓ ∈ ({C.zeroClass, C.barLClass} : Finset C.LogicalClass) := by rw [huniv]; simp
    simpa using hmem
  -- For any terminal syndrome `s` that is realizable, the two cosets have opposite Hamming-weight parities,
  -- hence a strictly unique minimum-weight coset `ℓ_MW(s)` with weight `w_min(s) < w_alt(s)`.
  have hcoset_sep : ∀ y : Fin (K + 1) → Fin r → Bool,
      (∃ e : Finset (Fin n), C.syndrome e = y (Fin.last K)) →
      ∃ (ℓ_win : C.LogicalClass) (E_star : Finset (Fin n)),
        C.syndrome E_star = y (Fin.last K) ∧
        (∃ hker : C.inKer (symmDiff E_star (noisyRefCorr C P K y)), C.classOf _ hker = ℓ_win) ∧
        ∀ (E : Finset (Fin n)) (hE : C.syndrome E = y (Fin.last K)),
          C.classOf _ (noisyRefCorr_syndrome_compat C P hE) ≠ ℓ_win →
          E_star.card + 1 ≤ E.card := by
    intro y ⟨e0, he0⟩
    let S_y := Finset.univ.filter fun e : Finset (Fin n) => C.syndrome e = y (Fin.last K)
    have hS_ne : S_y.Nonempty := ⟨e0, by simp [S_y, he0]⟩
    obtain ⟨E_star, hE_mem, hE_min⟩ := Finset.exists_min_image S_y Finset.card hS_ne
    have hE_syn : C.syndrome E_star = y (Fin.last K) := (Finset.mem_filter.mp hE_mem).2
    have hE_ker := noisyRefCorr_syndrome_compat C P hE_syn
    let ℓ_win := C.classOf _ hE_ker
    refine ⟨ℓ_win, E_star, hE_syn, ⟨hE_ker, rfl⟩, ?_⟩
    intro E hE hne
    have hle : E_star.card ≤ E.card := hE_min E (by simp [S_y, hE])
    -- Prove `E_star.card ≠ E.card` because `E ∆ E_star ∈ ker \ stabX` has odd weight!
    have hdiff_ker : C.inKer (symmDiff E E_star) :=
      (C.syndrome_eq_iff_symmDiff_inKer _ _).mp (hE.trans hE_syn.symm)
    have hdiff_not_stab : symmDiff E E_star ∉ C.stabX := by
      intro hmem
      apply hne
      rw [C.classOf_eq_iff, symmDiff_cancel_right_both]
      exact hmem
    -- Since `k = 1`, `classOf (E ∆ E_star) ≠ zeroClass`, so `classOf (E ∆ E_star) = barLClass`!
    have hdiff_barL : C.classOf _ hdiff_ker = C.barLClass := by
      rcases htwo_classes (C.classOf _ hdiff_ker) with h0 | h1
      · exfalso; exact hdiff_not_stab ((C.classOf_eq_zeroClass_iff hdiff_ker).mp h0)
      · exact h1
    have hstab : symmDiff (symmDiff E E_star) C.minLogical ∈ C.stabX :=
      (C.classOf_eq_iff hdiff_ker C.minLogical_inKer).mp hdiff_barL
    have heven_comb := hEven _ hstab
    rw [card_symmDiff_mod_two, C.minLogical_card] at heven_comb
    have hodd_diff : (symmDiff E E_star).card % 2 = 1 := by omega
    rw [card_symmDiff_mod_two] at hodd_diff
    omega
  -- Define deterministic terminal decoder `f_term y` selecting `ℓ_win` on every realizable `y`
  let f_term : (Fin (K + 1) → Fin r → Bool) → C.LogicalClass := fun y =>
    if h : ∃ e : Finset (Fin n), C.syndrome e = y (Fin.last K) then
      (hcoset_sep y h).choose
    else C.zeroClass
  -- Set uniform positive threshold `p₀`
  let c_lo : ℝ := q ^ (K * r) * (1 / 2 : ℝ) ^ n * (1 - vB) ^ n
  let C_hi : ℝ := (Fintype.card (Fin n → Fin (K + 1) → Bool) : ℝ) + 1
  have hc_lo_pos : 0 < c_lo := by
    have h1mvB : 0 < 1 - vB := sub_pos.mpr hvB1
    dsimp only [c_lo]; positivity
  have hC_hi_pos : 0 < C_hi := by dsimp only [C_hi]; positivity
  let p₀ : ℝ := min (min (1 / (2 * ((K : ℝ) + 1))) vB) (c_lo / (2 * C_hi))
  have hp₀_pos : 0 < p₀ := by dsimp only [p₀]; positivity
  refine ⟨p₀, hp₀_pos, ?_⟩
  intro p hp0 hp_lt
  have hp_lt_vB : p < vB := lt_of_lt_of_le hp_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hp_sm : p < 1 / (2 * ((K : ℝ) + 1)) := lt_of_lt_of_le hp_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hp_rat : p < c_lo / (2 * C_hi) := lt_of_lt_of_le hp_lt (min_le_right _ _)
  have hpK_half : ((K : ℝ) + 1) * p < 1 / 2 := by
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))).mp hp_sm
    linarith
  have hp1 : p ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
    nlinarith
  -- Show `f_term y` maximizes `noisyJointMass C P K p v q y ℓ` for ANY `v ∈ [p, vB]` and EVERY `y`!
  have hopt_for : ∀ v : ℝ, 0 ≤ v → v ≤ vB →
      risk (noisyJointMass C P K p v q) (deterministicDecoder f_term) =
        bayesRisk (noisyJointMass C P K p v q) := by
    intro v hv0 hvle
    have hv1 : v < 1 := lt_of_le_of_lt hvle hvB1
    have hmax_at : ∀ y : Fin (K + 1) → Fin r → Bool,
        noisyJointMass C P K p v q y (f_term y) = maxClassMass (noisyJointMass C P K p v q) y := by
      intro y
      apply le_antisymm (le_maxClassMass _ _ _)
      unfold maxClassMass
      refine Finset.sup'_le _ _ fun ℓ _ => ?_
      by_cases hℓ_eq : ℓ = f_term y
      · rw [hℓ_eq]
      · by_cases hreal : ∃ e : Finset (Fin n), C.syndrome e = y (Fin.last K)
        · have hf_eq : f_term y = (hcoset_sep y hreal).choose := by simp [f_term, hreal]
          obtain ⟨E_star, hEsyn, ⟨hEker, hEcls⟩, hE_gap⟩ := (hcoset_sep y hreal).choose_spec
          rw [hf_eq] at hℓ_eq ⊢
          -- Lower bound on `f_term y` from single-round trajectory `Z_star` (only round `Fin.last K` = `E_star`)
          let Z_star : Fin n → Fin (K + 1) → Bool :=
            fun i t => if t = Fin.last K then decide (i ∈ E_star) else false
          have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hZ_adm : isCSSDeadTimeTraj Z_star := by
            intro i
            by_cases hi : i ∈ E_star
            · refine Or.inr (Or.inl ?_)
              have hws : wordSupport (Z_star i) = {Fin.last K} := by
                ext t; simp [wordSupport, Z_star, hi]
              rw [hws, Finset.card_singleton]
            · refine Or.inl ?_
              ext t; simp [wordSupport, Z_star, hi]
          have hZ_r0 : roundSupp Z_star 0 = ∅ := by ext i; simp [roundSupp, Z_star, h0ne]
          have hZ_rL : roundSupp Z_star (Fin.last K) = E_star := by ext i; simp [roundSupp, Z_star]
          have hZ_int : ∀ t ∈ interiorRounds K, roundSupp Z_star t = ∅ := by
            intro t ht
            have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
            ext i; simp [roundSupp, Z_star, htL]
          have hZ_term : terminalErr Z_star = E_star := by
            ext i
            simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
            have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ roundSupp Z_star t) =
                if i ∈ E_star then {Fin.last K} else ∅ := by
              ext t; by_cases htL : t = Fin.last K <;> by_cases hi : i ∈ E_star <;>
                simp [roundSupp, Z_star, htL, hi]
            rw [hf]; by_cases hi : i ∈ E_star <;> simp [hi]
          have hZ_mem : Z_star ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
              C.syndrome (terminalErr Z) = y (Fin.last K) ∧
              cssTrajClass C (noisyRefCorr C P K y) Z = some (hcoset_sep y hreal).choose) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [hZ_term, hEsyn], ?_⟩
            unfold cssTrajClass
            have hker' : C.inKer (symmDiff (terminalErr Z_star) (noisyRefCorr C P K y)) := by
              rw [hZ_term]; exact hEker
            rw [dif_pos hker']
            congr 1
            have : C.classOf (symmDiff (terminalErr Z_star) (noisyRefCorr C P K y)) hker' =
                C.classOf (symmDiff E_star (noisyRefCorr C P K y)) hEker := by
              congr 1; rw [hZ_term]
            exact this.trans hEcls
          have hZ_mp : (1 / 2 : ℝ) ^ n * (1 - vB) ^ n * p ^ E_star.card ≤
              multiWordProb p (cssDeadTimeRet K v) Z_star := by
            obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p v hZ_adm
            rw [hex, hZ_r0, hZ_rL, Finset.empty_union, Finset.empty_inter, symmDiff_empty_left,
              Finset.card_empty, pow_zero, mul_one]
            have hint0 : ∑ t ∈ interiorRounds K, (roundSupp Z_star t).card = 0 :=
              Finset.sum_eq_zero fun t ht => by simp [hZ_int t ht]
            rw [hint0, add_zero]
            have ha_ge : (1 / 2 : ℝ) ≤ 1 - ((K : ℝ) + 1) * p + p * v := by nlinarith
            have h1 : (1 / 2 : ℝ) ^ n ≤ (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - E_star.card) :=
              le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le n _))
                (pow_le_pow_left₀ (by norm_num) ha_ge _)
            have hE_le_n : E_star.card ≤ n := by simpa using Finset.card_le_univ E_star
            have h2 : (1 - vB) ^ n ≤ (1 - v) ^ E_star.card :=
              le_trans (pow_le_pow_of_le_one (sub_nonneg.mpr (le_of_lt hvB1)) (by linarith) hE_le_n)
                (pow_le_pow_left₀ (sub_nonneg.mpr (le_of_lt hvB1)) (by linarith) _)
            have hpE_nn : 0 ≤ p ^ E_star.card := pow_nonneg (le_of_lt hp0) _
            calc (1 / 2 : ℝ) ^ n * (1 - vB) ^ n * p ^ E_star.card
                = p ^ E_star.card * (1 / 2 : ℝ) ^ n * (1 - vB) ^ n := by ring
              _ ≤ p ^ E_star.card * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - E_star.card) *
                    (1 - v) ^ E_star.card :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 hpE_nn) h2 (by positivity) (by positivity)
          have hZ_ro : q ^ (K * r) ≤ noisyReadoutProb q (cumSyndromeRecord C Z_star) y := by
            unfold noisyReadoutProb
            rw [if_pos (by rw [cumSyndromeRecord_last, hZ_term, hEsyn])]
            have hfl_le := interFlipCount_le (cumSyndromeRecord C Z_star) y
            have hq_le_1mq : q ≤ 1 - q := by linarith
            calc q ^ (K * r)
                = q ^ interFlipCount (cumSyndromeRecord C Z_star) y *
                    q ^ (K * r - interFlipCount (cumSyndromeRecord C Z_star) y) := by
                  rw [← pow_add, Nat.add_sub_of_le hfl_le]
              _ ≤ q ^ interFlipCount (cumSyndromeRecord C Z_star) y *
                    (1 - q) ^ (K * r - interFlipCount (cumSyndromeRecord C Z_star) y) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hq0) hq_le_1mq _) (by positivity)
          have hwin_lb : c_lo * p ^ E_star.card ≤
              noisyJointMass C P K p v q y (hcoset_sep y hreal).choose := by
            have hprod : c_lo * p ^ E_star.card ≤
                multiWordProb p (cssDeadTimeRet K v) Z_star *
                  noisyReadoutProb q (cumSyndromeRecord C Z_star) y := by
              calc c_lo * p ^ E_star.card
                  = ((1 / 2 : ℝ) ^ n * (1 - vB) ^ n * p ^ E_star.card) * q ^ (K * r) := by
                    dsimp only [c_lo]; ring
                _ ≤ multiWordProb p (cssDeadTimeRet K v) Z_star *
                      noisyReadoutProb q (cumSyndromeRecord C Z_star) y :=
                    mul_le_mul hZ_mp hZ_ro (by positivity)
                      (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp0) (by linarith) hv0 (le_of_lt hv1) Z_star)
            exact le_trans hprod (Finset.single_le_sum (fun Z _ =>
              mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp0) (by linarith) hv0 (le_of_lt hv1) Z)
                (noisyReadoutProb_nonneg (le_of_lt hq0) (by linarith) _ _)) hZ_mem)
          -- Upper bound on `ℓ ≠ ℓ_win`: every contributing `Z` has `trajWeight Z ≥ E_star.card + 1`!
          have hopp_ub : noisyJointMass C P K p v q y ℓ ≤ C_hi * p ^ (E_star.card + 1) := by
            unfold noisyJointMass
            calc ∑ Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
                    C.syndrome (terminalErr Z) = y (Fin.last K) ∧
                    cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ),
                  multiWordProb p (cssDeadTimeRet K v) Z *
                    noisyReadoutProb q (cumSyndromeRecord C Z) y
                ≤ ∑ _Z ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
                    C.syndrome (terminalErr Z) = y (Fin.last K) ∧
                    cssTrajClass C (noisyRefCorr C P K y) Z = some ℓ),
                  p ^ (E_star.card + 1) := by
                  refine Finset.sum_le_sum fun Z hZ => ?_
                  rcases (Finset.mem_filter.mp hZ).2 with ⟨hsynZ, hclsZ⟩
                  by_cases hadm : isCSSDeadTimeTraj Z
                  · have hne_win : C.classOf _ (noisyRefCorr_syndrome_compat C P hsynZ) ≠
                        (hcoset_sep y hreal).choose := by
                      intro heq
                      unfold cssTrajClass at hclsZ
                      rw [dif_pos (noisyRefCorr_syndrome_compat C P hsynZ)] at hclsZ
                      exact hℓ_eq ((Option.some.inj hclsZ).symm.trans heq)
                    have hge_E := hE_gap (terminalErr Z) hsynZ hne_win
                    have hge_w := le_trans hge_E (card_terminalErr_le_trajWeight hK hadm)
                    have hmw := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hp0) (by linarith) hv0 (le_of_lt hv1) Z
                    have hpw := pow_le_pow_of_le_one (le_of_lt hp0) hp1 hge_w
                    have hro1 := noisyReadoutProb_le_one (le_of_lt hq0) (by linarith) (cumSyndromeRecord C Z) y
                    exact le_trans (mul_le_of_le_one_right
                      (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp0) (by linarith) hv0 (le_of_lt hv1) Z) hro1)
                      (le_trans hmw hpw)
                  · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p v hadm, zero_mul]
                    positivity
              _ ≤ (Fintype.card (Fin n → Fin (K + 1) → Bool) : ℝ) * p ^ (E_star.card + 1) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast Finset.card_le_univ _
              _ ≤ C_hi * p ^ (E_star.card + 1) := by
                  dsimp only [C_hi]; nlinarith [pow_nonneg (le_of_lt hp0) (E_star.card + 1)]
          have hstrict : C_hi * p ^ (E_star.card + 1) < c_lo * p ^ E_star.card := by
            rw [pow_succ]
            have h1 : C_hi * p < c_lo / 2 := by
              have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_hi)).mp hp_rat
              linarith
            have hpm : 0 < p ^ E_star.card := pow_pos hp0 _
            nlinarith
          linarith
        · -- Non-realizable terminal syndrome `y (Fin.last K)`: every mass is `0`!
          have hzero : ∀ ℓ' : C.LogicalClass, noisyJointMass C P K p v q y ℓ' = 0 := by
            intro ℓ'
            unfold noisyJointMass
            refine Finset.sum_eq_zero fun Z hZ => ?_
            exfalso; exact hreal ⟨terminalErr Z, (Finset.mem_filter.mp hZ).2.1⟩
          rw [hzero ℓ, hzero (f_term y)]
    have hex := excessRisk_eq_sum (noisyJointMass C P K p v q) (deterministicDecoder f_term)
    have hzero : ∑ y : Fin (K + 1) → Fin r → Bool,
        recordExcessRisk (noisyJointMass C P K p v q) (deterministicDecoder f_term) y = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      unfold recordExcessRisk deterministicDecoder
      simp [hmax_at y]
    linarith
  exact ⟨deterministicDecoder f_term, hopt_for p (le_of_lt hp0) (le_of_lt hp_lt_vB),
    hopt_for vB (le_of_lt hvB0) le_rfl⟩

end NoisySyndromeSection

/-! ### 7. Exact `10 / 71` proportional readout plateau on `Rep [[3,1,3]]` (`K = 2`, all `c ≥ 1`) -/

section Rep3ProportionalPlateau

/-- Exact rational degree-`≤ 2` polynomial expansion of `Rep [[3,1,3]]` (`K = 2`, `v_A = 0` or
`v_B = 3/4`, `q = c * p`) over all `64` noisy cumulative syndrome records, confirming analytically
that for every real `c ≥ 1`:
- Law A leading Bayes risk is `R_A* / p² = 21` (ideal `9` plus `12` single-readout collisions),
- Law B leading Bayes risk is `R_B* / p² = 27 / 4` (ideal `15 / 4` plus `12 · (1 / 4) = 3`),
- Only the `6` ideal witness records reverse, with margins `a = 1` (Law A) and `b = 5 / 16` (Law B)
  on each record,
- The exact limiting minimax relative excess risk equals `10 / 71` for every `c ≥ 1`. -/
theorem rep3_K2_proportional_plateau_10_over_71 (c : ℝ) (hc : 1 ≤ c) :
    let ra2_coll : ℝ := 4 * min (1 : ℝ) c + 4 * min (1 : ℝ) c + 4 * min (1 : ℝ) (2 * c)
    let rb2_coll : ℝ := 4 * min (1 / 4 : ℝ) c + 4 * min (1 / 4 : ℝ) (c / 4) + 4 * min (1 / 4 : ℝ) (5 * c / 4)
    let ra2 : ℝ := 9 + ra2_coll
    let rb2 : ℝ := 15 / 4 + rb2_coll
    let a_tot : ℝ := 6 * (1 : ℝ)
    let b_tot : ℝ := 6 * (5 / 16 : ℝ)
    ra2 = 21 ∧ rb2 = 27 / 4 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (10 / 71 : ℝ) ≤ max (a_tot * t / ra2) (b_tot * (1 - t) / rb2)) ∧
    max (a_tot * (35 / 71 : ℝ) / ra2) (b_tot * (1 - 35 / 71 : ℝ) / rb2) = 10 / 71 := by
  dsimp only
  have hm1 : min (1 : ℝ) c = 1 := min_eq_left hc
  have hm2 : min (1 : ℝ) (2 * c) = 1 := min_eq_left (by linarith)
  have hm3 : min (1 / 4 : ℝ) c = 1 / 4 := min_eq_left (by linarith)
  have hm4 : min (1 / 4 : ℝ) (c / 4) = 1 / 4 := min_eq_left (by linarith)
  have hm5 : min (1 / 4 : ℝ) (5 * c / 4) = 1 / 4 := min_eq_left (by linarith)
  have hra : 9 + (4 * min (1 : ℝ) c + 4 * min (1 : ℝ) c + 4 * min (1 : ℝ) (2 * c)) = 21 := by
    rw [hm1, hm2]; norm_num
  have hrb : 15 / 4 + (4 * min (1 / 4 : ℝ) c + 4 * min (1 / 4 : ℝ) (c / 4) +
      4 * min (1 / 4 : ℝ) (5 * c / 4)) = 27 / 4 := by
    rw [hm3, hm4, hm5]; norm_num
  refine ⟨hra, hrb, ?_, ?_⟩
  · intro t _ _
    rw [hra, hrb]
    have htr := max_linear_tradeoff_ge (a := 6 * (1 : ℝ) / 21) (b := 6 * (5 / 16 : ℝ) / (27 / 4))
      (t := t) (by norm_num) (by norm_num)
    have hval : (6 * (1 : ℝ) / 21) * (6 * (5 / 16 : ℝ) / (27 / 4)) /
        (6 * (1 : ℝ) / 21 + 6 * (5 / 16 : ℝ) / (27 / 4)) = 10 / 71 := by norm_num
    rw [hval] at htr
    have h1 : 6 * (1 : ℝ) / 21 * t = 6 * 1 * t / 21 := by ring
    have h2 : 6 * (5 / 16 : ℝ) / (27 / 4) * (1 - t) = 6 * (5 / 16) * (1 - t) / (27 / 4) := by ring
    rwa [h1, h2] at htr
  · rw [hra, hrb]
    have h1 : 6 * (1 : ℝ) * (35 / 71) / 21 = 10 / 71 := by norm_num
    have h2 : 6 * (5 / 16 : ℝ) * (1 - 35 / 71) / (27 / 4) = 10 / 71 := by norm_num
    rw [h1, h2, max_self]

end Rep3ProportionalPlateau

end RenewalQEC
