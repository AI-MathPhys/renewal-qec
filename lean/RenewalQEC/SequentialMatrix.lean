import RenewalQEC.SequentialIntervals

/-! # Supplement B.5. Simultaneous risk-matrix intervals

One count per marginal and one count per ordered off-diagonal cell.
The reverse cell counts the opposite type of disagreement. The same
simulated shots can be used throughout the matrix.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory
namespace Counts
variable {Ω Θ J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {α : ℝ}

theorem paired_identity {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    μ.real E - μ.real F = μ.real (E \ F) - μ.real (F \ E) := by
  have h := measureReal_inter_add_diff (μ := μ) (s := E) hF
  have g := measureReal_inter_add_diff (μ := μ) (s := F) hE
  rw [Set.inter_comm] at g
  linarith

theorem either_tail {p q : ℝ} {X Y : Ω → ℕ}
    (hx : BinCount μ n p X) (hy : BinCount μ n q Y) (ha : 0 ≤ α) :
    μ.real {ω | max 0 (upper n (α/2) (X ω) - lower n (α/2) (Y ω)) < p - q} ≤ α := by
  have hh : 0 ≤ α/2 := by positivity
  have h : μ.real ({ω | upper n (α/2) (X ω) < p} ∪ {ω | q < lower n (α/2) (Y ω)}) ≤ α :=
    (measureReal_union_le _ _).trans ((add_le_add (hx.upper_valid hh)
      (hy.lower_valid hh)).trans (by linarith))
  refine (measureReal_mono ?_).trans h
  intro ω hω
  by_cases e : upper n (α/2) (X ω) < p
  · exact Or.inl e
  · right
    exact lt_of_not_ge (fun hq => (not_lt_of_ge
      ((sub_le_sub (le_of_not_gt e) hq).trans (le_max_right 0 _))) hω)

variable [Fintype Θ] [Fintype J] [Nonempty Θ] [Nonempty J]

def perCell (Θ J : Type) [Fintype Θ] [Fintype J] (α : ℝ) :=
  α / (2 * Fintype.card Θ * Fintype.card J : ℝ)

def perPair (Θ J : Type) [Fintype Θ] [Fintype J] (α : ℝ) :=
  perCell Θ J α / ((Fintype.card J - 1 : ℕ) : ℝ)

omit [IsProbabilityMeasure μ] in
theorem cells (E : Θ → J → Set Ω)
    (h : ∀ i j, μ.real (E i j) ≤ perCell Θ J α) :
    μ.real (⋃ i, ⋃ j, E i j) ≤ α/2 := by
  have hθ : (0:ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hj : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  refine (measureReal_iUnion_fintype_le _).trans ?_
  apply le_trans (b := ∑ _ : Θ, ∑ _ : J, perCell Θ J α)
  · exact Finset.sum_le_sum fun i _ => (measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun j _ => h i j)
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,perCell]
    exact le_of_eq (by field_simp)

variable [DecidableEq J]

omit [IsProbabilityMeasure μ] in
theorem pairs (ha : 0 ≤ α) (E : Θ → J → J → Set Ω)
    (h : ∀ i j k, k ≠ j → μ.real (E i j k) ≤ perPair Θ J α) :
    μ.real (⋃ i, ⋃ j, ⋃ k ∈ Finset.univ.erase j, E i j k) ≤ α/2 := by
  apply cells
  intro i j
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk => h i j k (Finset.mem_erase.mp hk).1).trans ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, nsmul_eq_mul, perPair, mul_div_assoc']
  by_cases hz : Fintype.card J - 1 = 0
  · rw [hz]
    simp only [Nat.cast_zero,zero_mul,zero_div]
    unfold perCell
    positivity
  · have ht : (((Fintype.card J - 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hz
    exact le_of_eq (by field_simp)

def lowTable (n : ℕ) (α : ℝ) (N : Θ → J → Ω → ℕ) (ω : Ω) (i : Θ) (j : J) :=
  lower n (perCell Θ J α) (N i j ω)

def pairTable (n : ℕ) (α : ℝ) (D : Θ → J → J → Ω → ℕ) (ω : Ω) (i : Θ) (j k : J) :=
  if k = j then 0 else
    max 0 (upper n (perPair Θ J α / 2) (D i j k ω) -
      lower n (perPair Θ J α / 2) (D i k j ω))

/-- A simultaneous event for every law, every decoder and every ordered pair. -/
theorem joint_paired (ha : 0 ≤ α)
    (M : Θ → J → ℝ) (P : Θ → J → J → ℝ)
    (N : Θ → J → Ω → ℕ) (D : Θ → J → J → Ω → ℕ)
    (hN : ∀ i j, BinCount μ n (M i j) (N i j))
    (hD : ∀ i j k, k ≠ j → BinCount μ n (P i j k) (D i j k))
    (diff : ∀ i j k, M i j - M i k = P i j k - P i k j) :
    ∃ bad : Set Ω, μ.real bad ≤ α ∧
      (∀ ω ∉ bad, ∀ i j, lowTable n α N ω i j ≤ M i j) ∧
      (∀ ω ∉ bad, ∀ i j k, M i j - M i k ≤ pairTable n α D ω i j k) := by
  let E := fun i j => {ω | M i j < lowTable n α N ω i j}
  let F := fun i j k => {ω | pairTable n α D ω i j k < M i j - M i k}
  have he := cells (μ := μ) (α := α) E (fun i j =>
    (hN i j).lower_valid (by unfold perCell; positivity))
  have hf := pairs (μ := μ) ha F (by
    intro i j k h
    simp only [F, pairTable, if_neg h, diff i j k]
    exact either_tail (hD i j k h) (hD i k j (Ne.symm h))
      (by unfold perPair perCell; positivity))
  refine ⟨_, (measureReal_union_le _ _).trans ((add_le_add he hf).trans (by linarith)), ?_, ?_⟩
  · intro ω h i j
    exact le_of_not_gt fun e => h (Or.inl (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,e⟩⟩))
  · intro ω h i j k
    by_cases e : k = j
    · simp [e, pairTable]
    exact le_of_not_gt fun u => h (Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,Set.mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩,u⟩⟩⟩))

end Counts

end
end RenewalQEC.Sequential
