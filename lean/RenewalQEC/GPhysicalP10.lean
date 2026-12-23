import RenewalQEC.GCostCounts
import RenewalQEC.GPhysicalP9

/-! # G.5. P10 for any marked line, using the actual hidden-mask mixture -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


theorem cost_partition (hv : Valid v q 0) (hw : Valid w q 0) (ha : v ≤ 0.75) (hb : w ≤ 0.75)
    (x : ℕ → Symbol) (u : ℕ → Bool) (hx : ∀ i, u i = false → (x i).1 = false)
    (a n : ℕ) :
    cost v w q 0 (slice x a (n+1))*0.15^hit u a (n+1)*bridge q^cuts x u a n ≤
      cost v w q 0 (0 : Word (n+1)) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h : ∀ i < n, cut x u (a+i) ≠ 1
    · exact cost_whole hv hw ha hb x u hx a n h
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    obtain ⟨j,hj⟩ : ∃ j, n = i+1+j := ⟨n-(i+1),by omega⟩
    have hl := ih i hi a
    have hr := ih j (by omega) (a+(i+1))
    subst n
    rw [cuts_add x u a i j he,show i+1+j+1 = i+1+(j+1) by omega,hit_add]
    exact cost_merge hv hw x a hl hr

def extendShift (s : Record n) (i : ℕ) : Symbol :=
  if h : i < n+1 then augment n (0,s) ⟨i,h⟩ else (false,flat 2 false)

theorem extend_exact (s : Record n) : slice (extendShift s) 0 (n+1) = augment n (0,s) := by
  funext i
  simp only [slice,zero_add,extendShift,dif_pos i.isLt]

theorem real_P10 (hv : Valid v q 0) (hw : Valid w q 0) (ha : v ≤ 0.75) (hb : w ≤ 0.75)
    (s : Record n) (u : ℕ → Bool) (hs : ∀ i : Fin (n+1), u i.val = false → s.1 i = false)
    {k m j : ℕ} (h1 : hit u 0 (n+1) ≤ k) (h2 : cuts (extendShift s) u 0 n ≤ 2*m+j) :
    trueCost v w q 0 s ≤ H (n+1) v w q 0 (1/2) / (0.15^k*bridge q^(2*m+j)) := by
  have he (i : ℕ) (hi : u i = false) : (extendShift s i).1 = false := by
    unfold extendShift
    split
    · rename_i h
      exact hs ⟨i,h⟩ hi
    rfl
  have h := cost_partition hv hw ha hb (extendShift s) u he 0 n
  rw [extend_exact,cost_zero hv hw] at h
  rw [← cost_augment v w q 0 s (0 : Mask 2)]
  have hc := bridge_range hv.early
  exact P10 (cost_nn _ _ _ _ _) (by norm_num) (by norm_num) hc.1 hc.2 h1 h2 le_rfl h

theorem column_P10 {d : ℕ} (hv : Valid v q 0) (hw : Valid w q 0) (ha : v ≤ 0.75)
    (hb : w ≤ 0.75) (s : Square.Column.Obs d) (u : ℕ → Bool)
    (hs : ∀ i : Fin (2*d+1), u i.val = false → s.1 i = false)
    {k m j : ℕ} (h1 : hit u 0 (2*d+1) ≤ k) (h2 : cuts (extendShift s) u 0 (2*d) ≤ 2*m+j) :
    Square.Column.J v w q s ≤ H (2*d+1) v w q 0 (1/2) / (0.15^k*bridge q^(2*m+j)) :=
  real_P10 hv hw ha hb s u hs h1 h2

end
end RenewalQEC.Distance.Surface.Line
