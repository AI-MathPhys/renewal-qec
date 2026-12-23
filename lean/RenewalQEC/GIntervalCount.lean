import RenewalQEC.GCostCounts

/-! # G.5. Sharp accounting for an arbitrary finite family of overlapping intervals -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


variable {I : Type} [Fintype I] (a b : I → ℕ)

def covered (i : ℕ) : Bool := decide (∃ j, a j ≤ i ∧ i < b j)

def changes (i : ℕ) := if covered a b i ≠ covered a b (i+1) then 1 else (0:ℕ)

theorem hit_bound (n : ℕ) :
    hit (covered a b) 0 n ≤ ∑ j, (b j-a j) := by
  unfold hit
  simp only [zero_add]
  let f (i : ℕ) (j : I) := if i ∈ Ico (a j) (b j) then 1 else (0:ℕ)
  refine le_trans (b := ∑ i ∈ range n, ∑ j, f i j) (sum_le_sum fun i _ => ?_) ?_
  · by_cases h : ∃ j, a j ≤ i ∧ i < b j
    · obtain ⟨j,hj⟩ := h
      have ht : covered a b i = true := decide_eq_true ⟨j,hj⟩
      refine le_trans ?_ (single_le_sum (f := f i) (fun _ _ => Nat.zero_le _) (mem_univ j))
      simp [ht,f,hj.1,hj.2]
    simp [covered,h]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have h : (range n).filter (fun i => i ∈ Ico (a j) (b j)) ⊆ Ico (a j) (b j) :=
    fun i hi => (mem_filter.mp hi).2
  unfold f
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← Nat.card_Ico (a j) (b j)]
  exact card_le_card h

theorem endpoints (i : ℕ) (h : covered a b i ≠ covered a b (i+1)) :
    ∃ j, i+1 = a j ∨ i+1 = b j := by
  by_cases h1 : ∃ j, a j ≤ i ∧ i < b j
  · have h2 : ¬∃ j, a j ≤ i+1 ∧ i+1 < b j := fun e => h (by simp [covered,h1,e])
    obtain ⟨j,hl,hr⟩ := h1
    refine ⟨j,Or.inr ?_⟩
    have hn : ¬i+1 < b j := fun e => h2 ⟨j,by omega,e⟩
    omega
  have h2 : ∃ j, a j ≤ i+1 ∧ i+1 < b j := by
    by_contra e
    exact h (by simp [covered,h1,e])
  obtain ⟨j,hl,hr⟩ := h2
  refine ⟨j,Or.inl ?_⟩
  have hn : ¬a j ≤ i := fun e => h1 ⟨j,e,by omega⟩
  omega

theorem changes_bound (n : ℕ) :
    ∑ i ∈ range n, changes a b i ≤ 2*Fintype.card I := by
  let f (c i : ℕ) := if i+1 = c then 1 else (0:ℕ)
  have hf (c : ℕ) : ∑ i ∈ range n, f c i ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ range n, if i = c-1 then 1 else (0:ℕ) := by
        refine sum_le_sum fun i _ => ?_
        unfold f
        split_ifs <;> omega
      _ ≤ 1 := by rw [sum_ite_eq']; split <;> simp
  refine le_trans (b := ∑ i ∈ range n, ∑ j, (f (a j) i+f (b j) i)) (sum_le_sum fun i _ => ?_) ?_
  · unfold changes
    split
    · rename_i h
      obtain ⟨j,hj⟩ := endpoints a b i h
      refine le_trans ?_ (single_le_sum (f := fun j => f (a j) i+f (b j) i)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
      dsimp only [f]
      split_ifs <;> omega
    exact Nat.zero_le _
  rw [sum_comm]
  refine le_trans (b := ∑ _ : I, (2:ℕ)) (sum_le_sum fun j _ => ?_) ?_
  · rw [sum_add_distrib]
    exact Nat.add_le_add (hf _) (hf _)
  simp [mul_comm]

end
end RenewalQEC.Distance.Surface.Line
