import RenewalQEC.MathlibExt.RenewalProcess
import RenewalQEC.MathlibExt.BayesDecision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Minimal Three-Round Logical Ambiguity & Minimax Regret Floor

Formalizes:
* The three-qubit repetition code over `T` rounds (`rep3Syndrome`, `rep3SyndromeRecord`,
  `rep3LogicalClass`, `rep3JointMass`).
* The two explicit stationary renewal laws of Figure 1 and SI Section A.1 (`supp:note2`):
  - `witnessLawA`: `W ∈ {2, 5}` with probabilities `(2/3, 1/3)`, `p = 1/3`, `r_1 = 0`, `r_2 = 2/3`.
  - `witnessLawB`: `W ∈ {2, 11}` with probabilities `(8/9, 1/9)`, `p = 1/3`, `r_1 = 0`, `r_2 = 8/9`.
* Exact coincidence of their complete 2-round three-qubit fault distributions (`1/27` on the 27
  pairs without consecutive same-site faults, `0` otherwise).
* Main Eq. (1) (`eq:rev_three_round_witness_weights`): exact all-zero three-round syndrome masses
  `w_I(v) = 2 p³ v³`, `w_X(v) = p³ [1 + 2(1 - v)³]`, rational masses `(16, 29)/729` and
  `(1024, 731)/19683`, and optimal posteriors `29/45` (Law A → `X_L`) vs. `1024/1755` (Law B → `I`).
* **Corollary S1 (`cor:minimax_regret`)**: every common randomized decoder restricted to the
  shared 2-round calibration statistics and the 3-round syndrome record incurs worst-case excess
  logical error probability at least `3809 / 469476`.
-/

namespace RenewalQEC

open scoped BigOperators

/-! ### 1. Three-qubit repetition code over `T` rounds -/

/-- Parity-check map `H : {0,1}³ → {0,1}²`, `(x₀, x₁, x₂) ↦ (x₀ ⊕ x₁, x₁ ⊕ x₂)`. -/
def rep3Syndrome (x : Fin 3 → Bool) : Fin 2 → Bool :=
  fun c => if c = 0 then xor (x 0) (x 1) else xor (x 1) (x 2)

/-- Minimum-weight reference correction for a 2-bit syndrome increment of the 3-qubit code. -/
def rep3RefCorrection (s : Fin 2 → Bool) : Fin 3 → Bool :=
  match s 0, s 1 with
  | false, false => fun _ => false
  | true,  false => fun i => decide (i = 0)
  | true,  true  => fun i => decide (i = 1)
  | false, true  => fun i => decide (i = 2)

lemma rep3Syndrome_refCorrection (s : Fin 2 → Bool) :
    rep3Syndrome (rep3RefCorrection s) = s := by
  funext c
  fin_cases c <;> cases hs0 : s 0 <;> cases hs1 : s 1 <;>
    simp [rep3Syndrome, rep3RefCorrection, hs0, hs1]

lemma rep3Syndrome_eq_zero_iff (x : Fin 3 → Bool) :
    rep3Syndrome x = (fun _ => false) ↔ (∀ i, x i = x 0) := by
  constructor
  · intro h i
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [rep3Syndrome, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
    fin_cases i
    · rfl
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at h0 ⊢
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp [hx0, hx1, hx2] at h0 h1 ⊢
  · intro h
    funext c
    fin_cases c <;> simp [rep3Syndrome, h 1, h 2]

/-- Per-round syndrome increment record `y : Fin T → Fin 2 → Bool` of a 3-qubit trajectory. -/
def rep3SyndromeRecord {T : ℕ} (Z : Fin 3 → Fin T → Bool) : Fin T → Fin 2 → Bool :=
  fun t => rep3Syndrome (fun i => Z i t)

/-- Binary parity (XOR sum) of a `T`-round single-site fault word. -/
def wordParity {T : ℕ} (z : Fin T → Bool) : Bool :=
  decide ((wordSupport z).card % 2 = 1)

/-- Terminal accumulated physical `X` error across `T` rounds. -/
def rep3TerminalError {T : ℕ} (Z : Fin 3 → Fin T → Bool) : Fin 3 → Bool :=
  fun i => wordParity (Z i)

/-- Terminal logical `X` class (`false` = reference class, `true` = flipped by `X₁X₂X₃`)
relative to the minimum-weight reference correction of the terminal syndrome. -/
def rep3LogicalClass {T : ℕ} (Z : Fin 3 → Fin T → Bool) : Bool :=
  let e := rep3TerminalError Z
  xor (e 0) (rep3RefCorrection (rep3Syndrome e) 0)

/-- Joint record-and-logical-class mass `W(y, ℓ)` for the 3-qubit repetition code over `T` rounds
under independent stationary renewal faults `(p, r)`. -/
def rep3JointMass {T : ℕ} (p : ℝ) (r : ℕ → ℝ)
    (y : Fin T → Fin 2 → Bool) (ℓ : Bool) : ℝ :=
  ∑ Z ∈ Finset.univ.filter (fun Z : Fin 3 → Fin T → Bool =>
      rep3SyndromeRecord Z = y ∧ rep3LogicalClass Z = ℓ),
    multiWordProb p r Z

lemma rep3JointMass_nonneg {T : ℕ} {p : ℝ} {r : ℕ → ℝ}
    (hnn : ∀ z : Fin T → Bool, 0 ≤ wordProb p r z)
    (y : Fin T → Fin 2 → Bool) (ℓ : Bool) :
    0 ≤ rep3JointMass p r y ℓ := by
  refine Finset.sum_nonneg fun Z _ => ?_
  exact Finset.prod_nonneg fun i _ => hnn (Z i)

/-- On the all-zero `T`-round syndrome record `y₀ = 0`, every compatible 3-qubit trajectory
consists of three identical copies of a single-site word `z : Fin T → Bool`, and its logical
class is `wordParity z` (`false` = `I`, `true` = `X_L`). -/
theorem rep3JointMass_allZero {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (ℓ : Bool) :
    rep3JointMass p r (fun (_ : Fin T) (_ : Fin 2) => false) ℓ =
      ∑ z ∈ Finset.univ.filter (fun z : Fin T → Bool => wordParity z = ℓ),
        (wordProb p r z) ^ 3 := by
  unfold rep3JointMass
  refine Finset.sum_bij (fun Z _ => Z 0) ?_ ?_ ?_ ?_
  · intro Z hZ
    rcases (Finset.mem_filter.mp hZ).2 with ⟨hrec, hcls⟩
    have hsame : ∀ i : Fin 3, Z i = Z 0 := by
      intro i
      funext t
      have ht : rep3Syndrome (fun j => Z j t) = (fun _ => false) := congrFun hrec t
      exact (rep3Syndrome_eq_zero_iff _).mp ht i
    have hterm_same : ∀ i : Fin 3, rep3TerminalError Z i = wordParity (Z 0) := by
      intro i; simp [rep3TerminalError, hsame i]
    have hsyn0 : rep3Syndrome (rep3TerminalError Z) = (fun _ => false) :=
      (rep3Syndrome_eq_zero_iff _).mpr fun i => by rw [hterm_same i, hterm_same 0]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [rep3LogicalClass, hsyn0, rep3RefCorrection, rep3TerminalError] using hcls
  · intro Z₁ hZ₁ Z₂ hZ₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hZ₁).2.1
    have h2 := (Finset.mem_filter.mp hZ₂).2.1
    funext i t
    have hi1 : Z₁ i t = Z₁ 0 t := (rep3Syndrome_eq_zero_iff _).mp (congrFun h1 t) i
    have hi2 : Z₂ i t = Z₂ 0 t := (rep3Syndrome_eq_zero_iff _).mp (congrFun h2 t) i
    rw [hi1, hi2, heq]
  · intro z hz
    have hpar : wordParity z = ℓ := (Finset.mem_filter.mp hz).2
    refine ⟨fun _ => z, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · funext t
      exact (rep3Syndrome_eq_zero_iff _).mpr fun _ => rfl
    · have hsyn0 : rep3Syndrome (rep3TerminalError (fun _ : Fin 3 => z)) = (fun _ => false) :=
        (rep3Syndrome_eq_zero_iff _).mpr fun _ => rfl
      simp [rep3LogicalClass, hsyn0, rep3RefCorrection, rep3TerminalError, hpar]
  · intro Z hZ
    have hrec := (Finset.mem_filter.mp hZ).2.1
    have hsame : ∀ i : Fin 3, Z i = Z 0 := by
      intro i; funext t
      exact (rep3Syndrome_eq_zero_iff _).mp (congrFun hrec t) i
    unfold multiWordProb
    simp [Fin.prod_univ_three, hsame 1, hsame 2, pow_succ]

/-! ### 2. Main Eq. (1): Exact three-round all-zero weights for `p = 1/3, r₁ = 0, r₂ = v` -/

lemma wordParity_fin3 (z : Fin 3 → Bool) :
    wordParity z = xor (xor (z 0) (z 1)) (z 2) := by
  unfold wordParity wordSupport
  have hcard : (Finset.univ.filter (fun t : Fin 3 => z t = true)).card =
      (Finset.univ.filter (fun t : Fin 3 =>
        (match t with | ⟨0, _⟩ => z 0 | ⟨1, _⟩ => z 1 | ⟨2, _⟩ => z 2) = true)).card := by
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases t <;> rfl
  rw [hcard]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> decide

/-- **Main Eq. (1)** (`eq:rev_three_round_witness_weights`):
For independent stationary renewal faults with `p = 1/3`, `r₁ = 0`, and `r₂ = v`,
the all-zero three-round syndrome record `y₀ = (00, 00, 00)` has exact joint masses
`w_I(v) = 2 p³ v³` and `w_X(v) = p³ [1 + 2(1 - v)³]`. -/
theorem three_round_allZero_weights {r : ℕ → ℝ} (hr1 : r 1 = 0) (v : ℝ) (hr2 : r 2 = v) :
    rep3JointMass (1 / 3 : ℝ) r (fun (_ : Fin 3) (_ : Fin 2) => false) false =
      2 * (1 / 3 : ℝ) ^ 3 * v ^ 3 ∧
    rep3JointMass (1 / 3 : ℝ) r (fun (_ : Fin 3) (_ : Fin 2) => false) true =
      (1 / 3 : ℝ) ^ 3 * (1 + 2 * (1 - v) ^ 3) := by
  have hword : ∀ z : Fin 3 → Bool,
      wordProb (1 / 3 : ℝ) r z =
        match z 0, z 1, z 2 with
        | false, false, false => v / 3
        | true,  false, true  => v / 3
        | true,  false, false => (1 - v) / 3
        | false, false, true  => (1 - v) / 3
        | false, true,  false => 1 / 3
        | true,  true,  false => 0
        | false, true,  true  => 0
        | true,  true,  true  => 0 := by
    intro z
    have h3 := wordProb_three (1 / 3 : ℝ) r z
    dsimp only at h3
    rw [h3, hr1, hr2]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> ring
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ t => match t with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      invFun := fun z => (z 0, z 1, z 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun z => by funext t; fin_cases t <;> rfl }
  have hsumBool : ∀ f : Bool → ℝ, ∑ b : Bool, f b = f false + f true := by
    intro f
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hu, Finset.sum_pair (by decide)]
  have hsum_eq : ∀ ℓ : Bool,
      rep3JointMass (1 / 3 : ℝ) r (fun (_ : Fin 3) (_ : Fin 2) => false) ℓ =
      ∑ t : Bool × Bool × Bool,
        if xor (xor t.1 t.2.1) t.2.2 = ℓ then (wordProb (1 / 3 : ℝ) r (e t)) ^ 3 else 0 := by
    intro ℓ
    rw [rep3JointMass_allZero, Finset.sum_filter]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨b0, b1, b2⟩ _ => ?_
    have hp : wordParity (e (b0, b1, b2)) = xor (xor b0 b1) b2 := by
      rw [wordParity_fin3]; rfl
    rw [hp]
  constructor
  · rw [hsum_eq false]
    simp only [Fintype.sum_prod_type, hsumBool, hword, e]
    norm_num
    ring
  · rw [hsum_eq true]
    simp only [Fintype.sum_prod_type, hsumBool, hword, e]
    norm_num
    ring

/-! ### 3. Explicit Witness Laws A and B (Figure 1 & SI Section A.1) -/

/-- Witness Law A: `W ∈ {2, 5}` with probabilities `2/3` and `1/3` (`𝔼[W] = 3`, `p = 1/3`,
`r₁ = 0`, `r₂ = 2/3`). -/
noncomputable def witnessLawA : WaitingTimeLaw where
  pmf w := if w = 2 then 2 / 3 else if w = 5 then 1 / 3 else 0
  pmf_zero := by norm_num
  pmf_nonneg w := by split_ifs <;> norm_num
  pmf_summable :=
    summable_of_ne_finset_zero (s := {2, 5}) fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  tsum_pmf := by
    rw [tsum_eq_sum (s := {2, 5})]
    · rw [Finset.sum_pair (by decide)]; norm_num
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  mean_summable :=
    summable_of_ne_finset_zero (s := {2, 5}) fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]

/-- Witness Law B: `W ∈ {2, 11}` with probabilities `8/9` and `1/9` (`𝔼[W] = 3`, `p = 1/3`,
`r₁ = 0`, `r₂ = 8/9`). -/
noncomputable def witnessLawB : WaitingTimeLaw where
  pmf w := if w = 2 then 8 / 9 else if w = 11 then 1 / 9 else 0
  pmf_zero := by norm_num
  pmf_nonneg w := by split_ifs <;> norm_num
  pmf_summable :=
    summable_of_ne_finset_zero (s := {2, 11}) fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  tsum_pmf := by
    rw [tsum_eq_sum (s := {2, 11})]
    · rw [Finset.sum_pair (by decide)]; norm_num
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  mean_summable :=
    summable_of_ne_finset_zero (s := {2, 11}) fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]

lemma witnessLawA_params :
    witnessLawA.rate = 1 / 3 ∧
    returnProb witnessLawA.pmf 1 = 0 ∧
    returnProb witnessLawA.pmf 2 = 2 / 3 := by
  have hmean : witnessLawA.mean = 3 := by
    unfold WaitingTimeLaw.mean witnessLawA
    rw [tsum_eq_sum (s := {2, 5})]
    · rw [Finset.sum_pair (by decide)]; norm_num
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  refine ⟨by rw [WaitingTimeLaw.rate, hmean], ?_, ?_⟩
  · rw [returnProb_one]; simp [witnessLawA]
  · rw [returnProb_two]; simp [witnessLawA]

lemma witnessLawB_params :
    witnessLawB.rate = 1 / 3 ∧
    returnProb witnessLawB.pmf 1 = 0 ∧
    returnProb witnessLawB.pmf 2 = 8 / 9 := by
  have hmean : witnessLawB.mean = 3 := by
    unfold WaitingTimeLaw.mean witnessLawB
    rw [tsum_eq_sum (s := {2, 11})]
    · rw [Finset.sum_pair (by decide)]; norm_num
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  refine ⟨by rw [WaitingTimeLaw.rate, hmean], ?_, ?_⟩
  · rw [returnProb_one]; simp [witnessLawB]
  · rw [returnProb_two]; simp [witnessLawB]

/-- Complete 2-round indistinguishability of Laws A and B: every 3-qubit 2-round trajectory
has probability `1/27` if no qubit has consecutive faults `(1, 1)` (exactly `27` such trajectories),
and `0` otherwise. -/
theorem witnessLaws_two_round_identical (Z : Fin 3 → Fin 2 → Bool) :
    multiWordProb witnessLawA.rate (returnProb witnessLawA.pmf) Z =
      multiWordProb witnessLawB.rate (returnProb witnessLawB.pmf) Z ∧
    multiWordProb witnessLawA.rate (returnProb witnessLawA.pmf) Z =
      (if ∀ i : Fin 3, ¬(Z i 0 = true ∧ Z i 1 = true) then 1 / 27 else 0) ∧
    (Finset.univ.filter fun Z' : Fin 3 → Fin 2 → Bool =>
      ∀ i : Fin 3, ¬(Z' i 0 = true ∧ Z' i 1 = true)).card = 27 := by
  rcases witnessLawA_params with ⟨hpA, hr1A, _⟩
  rcases witnessLawB_params with ⟨hpB, hr1B, _⟩
  have hsingle : ∀ (r : ℕ → ℝ), r 1 = 0 → ∀ z : Fin 2 → Bool,
      wordProb (1 / 3 : ℝ) r z = if ¬(z 0 = true ∧ z 1 = true) then 1 / 3 else 0 := by
    intro r hr1 z
    rw [wordProb_two, hr1]
    cases z 0 <;> cases z 1 <;> norm_num
  have hmulti : ∀ (r : ℕ → ℝ), r 1 = 0 →
      multiWordProb (1 / 3 : ℝ) r Z =
        if ∀ i : Fin 3, ¬(Z i 0 = true ∧ Z i 1 = true) then 1 / 27 else 0 := by
    intro r hr1
    unfold multiWordProb
    simp_rw [hsingle r hr1]
    by_cases hall : ∀ i : Fin 3, ¬(Z i 0 = true ∧ Z i 1 = true)
    · rw [if_pos hall]
      have hprod : ∏ i : Fin 3, (if ¬(Z i 0 = true ∧ Z i 1 = true) then (1 / 3 : ℝ) else 0) =
          ∏ _i : Fin 3, (1 / 3 : ℝ) :=
        Finset.prod_congr rfl fun i _ => if_pos (hall i)
      rw [hprod]
      norm_num
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [if_neg (not_not.mpr hi)]
  rw [hpA, hpB, hmulti _ hr1A, hmulti _ hr1B]
  refine ⟨rfl, rfl, ?_⟩
  have hsum := sum_multiWordProb (n := 3) (T := 2) (1 / 3 : ℝ) (returnProb witnessLawA.pmf)
  have hrew : ∑ Z' : Fin 3 → Fin 2 → Bool, multiWordProb (1 / 3 : ℝ) (returnProb witnessLawA.pmf) Z' =
      ∑ Z' : Fin 3 → Fin 2 → Bool,
        if ∀ i : Fin 3, ¬(Z' i 0 = true ∧ Z' i 1 = true) then (1 / 27 : ℝ) else 0 :=
    Finset.sum_congr rfl fun Z' _ => by
      unfold multiWordProb
      simp_rw [hsingle _ hr1A]
      by_cases hall : ∀ i : Fin 3, ¬(Z' i 0 = true ∧ Z' i 1 = true)
      · rw [if_pos hall]
        have hprod : ∏ i : Fin 3, (if ¬(Z' i 0 = true ∧ Z' i 1 = true) then (1 / 3 : ℝ) else 0) =
            ∏ _i : Fin 3, (1 / 3 : ℝ) :=
          Finset.prod_congr rfl fun i _ => if_pos (hall i)
        rw [hprod]; norm_num
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_not.mpr hi))
  rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcast : ((Finset.univ.filter fun Z' : Fin 3 → Fin 2 → Bool =>
      ∀ i : Fin 3, ¬(Z' i 0 = true ∧ Z' i 1 = true)).card : ℝ) = 27 := by linarith
  exact_mod_cast hcast

/-- Exact rational all-zero masses and favored-class posterior probabilities for Laws A and B
(Figure 1d & SI Section A.1). -/
theorem witnessLaws_allZero_exact_values :
    let W_A := rep3JointMass witnessLawA.rate (returnProb witnessLawA.pmf)
    let W_B := rep3JointMass witnessLawB.rate (returnProb witnessLawB.pmf)
    let y0 : Fin 3 → Fin 2 → Bool := fun _ _ => false
    W_A y0 false = 16 / 729 ∧ W_A y0 true = 29 / 729 ∧
    W_B y0 false = 1024 / 19683 ∧ W_B y0 true = 731 / 19683 ∧
    W_A y0 true / (W_A y0 false + W_A y0 true) = 29 / 45 ∧
    W_B y0 false / (W_B y0 false + W_B y0 true) = 1024 / 1755 := by
  rcases witnessLawA_params with ⟨hpA, hr1A, hr2A⟩
  rcases witnessLawB_params with ⟨hpB, hr1B, hr2B⟩
  have hA := three_round_allZero_weights hr1A (2 / 3) hr2A
  have hB := three_round_allZero_weights hr1B (8 / 9) hr2B
  rw [← hpA] at hA
  rw [← hpB] at hB
  dsimp only
  rw [hA.1, hA.2, hB.1, hB.2, hpA, hpB]
  norm_num

/-- **Corollary S1 (`cor:minimax_regret` — Three-round minimax regret floor)**:
For Witness Laws A and B (which have identical 2-round three-qubit distributions), every
common (possibly randomized) three-round decoder `δ` incurs worst-case excess logical error
probability at least `3809 / 469476 ∈ (0.008113, 0.008114)`. -/
theorem three_round_minimax_regret_floor
    (δ : RandomizedDecoder (Fin 3 → Fin 2 → Bool) Bool) :
    let W_A := rep3JointMass witnessLawA.rate (returnProb witnessLawA.pmf)
    let W_B := rep3JointMass witnessLawB.rate (returnProb witnessLawB.pmf)
    (8113 : ℝ) / 1000000 < (3809 : ℝ) / 469476 ∧
    (3809 : ℝ) / 469476 ≤
      max (risk W_A δ - bayesRisk W_A) (risk W_B δ - bayesRisk W_B) := by
  dsimp only
  set W_A := rep3JointMass witnessLawA.rate (returnProb witnessLawA.pmf)
  set W_B := rep3JointMass witnessLawB.rate (returnProb witnessLawB.pmf)
  let y0 : Fin 3 → Fin 2 → Bool := fun _ _ => false
  rcases witnessLaws_allZero_exact_values with ⟨hA0, hA1, hB0, hB1, _, _⟩
  change W_A y0 false = 16 / 729 at hA0
  change W_A y0 true = 29 / 729 at hA1
  change W_B y0 false = 1024 / 19683 at hB0
  change W_B y0 true = 731 / 19683 at hB1
  have hmaxA : maxClassMass W_A y0 = 29 / 729 := by
    rw [maxClassMass_bool, hA0, hA1]; norm_num
  have hmaxB : maxClassMass W_B y0 = 1024 / 19683 := by
    rw [maxClassMass_bool, hB0, hB1]; norm_num
  have hbound := minimax_single_record_two_law W_A W_B y0 true
    (gA := 13 / 729) (gB := 293 / 19683) (by norm_num) (by norm_num)
    (fun ℓ hℓ => by
      cases ℓ
      · rw [hmaxA, hA0]; norm_num
      · exact absurd rfl hℓ)
    (by rw [hmaxB, hB1]; norm_num)
    δ
  have hconst : (13 / 729 : ℝ) * (293 / 19683) / (13 / 729 + 293 / 19683) = 3809 / 469476 := by
    norm_num
  exact ⟨by norm_num, by linarith⟩

end RenewalQEC
