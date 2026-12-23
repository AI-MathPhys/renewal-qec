import RenewalQEC.GIntervalCount
import RenewalQEC.GPhysicalP10

/-! # G.5. P10 with the exact charge for contacts outside the union of intervals -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


variable {I : Type} [Fintype I] (a b : I → ℕ)

def unpaid (u : ℕ → Bool) (t : Fin n → Mask 2) :=
  ∑ i, if u i.val = false ∧ u (i.val+1) = false ∧ t i ≠ flat 2 false then 1 else (0:ℕ)

theorem cuts_bound (s : Record n) :
    cuts (extendShift s) (covered a b) 0 n ≤
      2*Fintype.card I+unpaid (covered a b) s.2 := by
  refine le_trans ?_ (Nat.add_le_add_right (changes_bound a b n) _)
  simp only [cuts,zero_add,unpaid]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : (extendShift s (i.val+1)).2 = s.2 i := by
    rw [extendShift,dif_pos (by omega)]
    change (augment n (0,s) i.succ).2 = _
    simp [augment]
  unfold cut changes
  rw [he]
  cases hu : covered a b i.val <;> cases hv : covered a b (i.val+1) <;> simp

theorem interval_P10 {d : ℕ} (hv : Valid v q 0) (hw : Valid w q 0) (ha : v ≤ 0.75)
    (hb : w ≤ 0.75) (s : Square.Column.Obs d)
    (hs : ∀ i : Fin (2*d+1), s.1 i = true → ∃ j, a j ≤ i.val ∧ i.val < b j)
    (l : I → ℕ) (hl : ∀ j, b j-a j ≤ l j) :
    Square.Column.J v w q s ≤ H (2*d+1) v w q 0 (1/2) /
      (0.15^(∑ j, l j)*bridge q^(2*Fintype.card I+unpaid (covered a b) s.2)) := by
  refine column_P10 hv hw ha hb s (covered a b) ?_
    ((hit_bound a b _).trans (sum_le_sum fun j _ => hl j)) (cuts_bound a b s)
  intro i hi
  cases he : s.1 i
  · rfl
  have hh : covered a b i.val = true := decide_eq_true (hs i he)
  exact (Bool.false_ne_true (hi.symm.trans hh)).elim

end
end RenewalQEC.Distance.Surface.Line
