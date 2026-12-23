import RenewalQEC.GCheckIndex

/-! # G.4. A checkable interior-cell condition for a full marginal -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}
open Lattice
open scoped Classical
variable {V W R Q n : ℕ} {v w q r : ℝ} {b : Bool}

def inside (n A B k : ℕ) :=
  Nat.ble (Nat.succ k) n && Nat.ble 1 B &&
  Nat.ble (Nat.succ (Nat.mul B (Nat.pow k 4))) (Nat.mul A (Nat.pow n 4)) &&
  Nat.ble (Nat.succ (Nat.mul A (Nat.pow n 4))) (Nat.mul B (Nat.pow (Nat.succ k) 4))

theorem inside_cell {k : ℕ} (h : inside n A B k = true) :
    0 < B ∧ ∃ i : Fin n, i.val = k ∧ level i.castSucc < (A:ℝ)/B ∧ (A:ℝ)/B < level i.succ := by
  simp only [inside,Bool.and_eq_true,Nat.ble_eq] at h
  have hk : k < n := h.1.1.1
  have hb : 0 < B := h.1.1.2
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  have hl : B*k^4 < A*n^4 := h.1.2
  have hu : A*n^4 < B*(k+1)^4 := h.2
  refine ⟨hb,⟨k,hk⟩,rfl,?_,?_⟩
  · change (k:ℝ)^4/n^4 < (A:ℝ)/B
    rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (B:ℝ)]
    exact_mod_cast hl
  change (A:ℝ)/B < (↑(k+1:ℕ):ℝ)^4/n^4
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (B:ℝ)]
  exact_mod_cast hu

theorem interior_bound {k : ℕ} (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r)
    (pow : Bool) (i : State n r) (s : Symbol) (j : Fin 3)
    (he : forward v q r s (vector i.2.1.val) (masks j) / (grid hn hv hw pow).A i s = A/B)
    (hc : inside n A B k = true) (hf : fracOK pow n A B k S l u = true) :
    Bounds S ((1+k)*S+l) ((1+k)*S+u)
      (∑ z, (grid hn hv hw pow).d i s z * indexVec j ((grid hn hv hw pow).dest i s z)) := by
  obtain ⟨hb,f,rfl,hl,hu⟩ := inside_cell hc
  have hx : (A:ℝ)/B ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(level_mem hn _).1.trans hl.le,hu.le.trans (level_mem hn _).2⟩
  rw [index_step hn hv hw pow i s j hx he,axis_mean hn pow hx f hl hu,← add_assoc]
  have ha : Bounds S ((1+f.val)*S) ((1+f.val)*S) (1+f.val) := by simp [Bounds]
  exact ha.add (ratio_bounds hb hf)

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
