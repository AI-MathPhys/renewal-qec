import RenewalQEC.GMenuFloor

/-! # G.5. The finite menu cost on a physical square -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match SuppG
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {M N : ℕ} {p v w q r c t B C V : ℝ}

def weighted (M : ℕ) (p v w q r B C : ℝ) :=
  ∑ o : Out M, min (exp (-B)*mass p v q r o) (exp (-C)*mass p w q r (opposite o))

theorem Block.common (T : Block p v w q r) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (x : T.Input) : 0 < T.A x ↔ 0 < T.B x :=
  pair_support (raw_nonneg h) (raw_nonneg {h with recur := hw})
    (report T.cut.1.1 T.cut.1.2) (shifted T.cut) x

theorem Block.shared_eq (T : Block p v w q r) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ rangeT) :
    shared T.A T.B t = blockH p v w q r t T.cut := by
  refine Eq.trans ?_ (T.paired h hw ht)
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < T.A x
  · exact if_pos ⟨hx,(T.common h hw x).mp hx⟩
  rw [commonWeight,if_neg (fun e => hx e.1)]
  exact (null_weight (T.nn h hw x).1 (T.nn h hw x).2 (T.common h hw x) ht hx).symm

def menuObj (T : I → Block p v w q r) (B C : ℝ) :=
  normalized (fun u => ∑ i, log (blockH p v w q r u (T i).cut)) B C

omit [DecidableEq I] in
theorem menuObj_cont (T : I → Block p v w q r) (B C : ℝ) :
    ContinuousOn (menuObj T B C) rangeT := by
  refine normalized_cont (continuousOn_finsetSum _ fun i _ => ?_) _ _
  exact (shared_log_cont (a := F p v q r (T i).cut.1.1 (T i).cut.1.2)
    (b := fun y => F p w q r (T i).cut.1.1 (T i).cut.1.2 (shift (T i).cut y))
    (t := 0) (T i).active).continuousOn

set_option synthInstance.maxSize 256 in
theorem Placement.menu_bound {T : I → Block p v w q r} (D : Placement T M N c)
    (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    {l u : I → ℝ} (hu : ∀ i x, 0 < (T i).A x →
      Match.score (T i).A (T i).B x ∈ Set.Icc (l i) (u i))
    (hv : (∑ i, (u i-l i)^2/4) ≤ V) (B C : ℝ) :
    c^N*exp (least (menuObj T B C) - √V) ≤ weighted M p v w q r B C := by
  obtain ⟨t,ht,hm⟩ := minimum_exists (menuObj_cont T B C)
  have he (s) (hs : s ∈ rangeT) :
      menuObj T B C s = objective (fun i => (T i).A) (fun i => (T i).B) B C s := by
    simp only [menuObj,objective,normalized,Block.shared_eq _ h hw hs]
  have hm' : IsMinOn (objective (fun i => (T i).A) (fun i => (T i).B) B C) rangeT t := by
    intro s hs
    change objective _ _ _ _ t ≤ objective _ _ _ _ s
    rw [← he t ht,← he s hs]
    exact hm hs
  rw [least_eq ht hm,he t ht]
  refine le_trans ?_ (D.risk h hw hc (exp_pos (-B)).le (exp_pos (-C)).le)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc.1 _)
  exact range_floor (a := fun i => (T i).A) (b := fun i => (T i).B)
    (fun i x => ((T i).nn h hw x).1) (fun i x => ((T i).nn h hw x).2)
    (fun i => (T i).common h hw)
    (fun i => ((T i).shared_eq h hw ht).symm ▸ block_pos (T i).active t) ht hm' hu hv

end
end RenewalQEC.Distance.Surface.Square
