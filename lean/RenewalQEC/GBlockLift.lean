import RenewalQEC.GLiftProduct

/-! # G.5. Physical matched block copies and an exact common-input representation -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset SuppG
open scoped Classical
variable {p v w q r t : ℝ}

abbrev Block.Input (T : Block p v w q r) := Report T.width × Trial T.width × Trial T.width

def Block.A (T : Block p v w q r) : T.Input → ℝ :=
  Match.left (raw p v q r) (raw p w q r) (report T.cut.1.1 T.cut.1.2) (shifted T.cut)

def Block.B (T : Block p v w q r) : T.Input → ℝ :=
  Match.right (raw p v q r) (raw p w q r) (report T.cut.1.1 T.cut.1.2) (shifted T.cut)

theorem Block.matching (T : Block p v w q r) (z : T.Input)
    (hz : T.A z ≠ 0 ∨ T.B z ≠ 0) :
    report T.cut.1.1 T.cut.1.2 z.2.1 = shifted T.cut z.2.2 := by
  have hd : Match.density (raw p v q r) (raw p w q r)
      (report T.cut.1.1 T.cut.1.2) (shifted T.cut) z ≠ 0 := by
    rcases hz with hz|hz <;> exact (mul_ne_zero_iff.mp hz).1
  obtain ⟨hl,hr,_⟩ := Match.active hd
  exact hl.trans hr.symm

theorem Block.nn (T : Block p v w q r) (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (z : T.Input) : 0 ≤ T.A z ∧ 0 ≤ T.B z := by
  have h' : Params p w q r := {h with recur := hw}
  have he := Match.pair_nonneg (raw_nonneg h) (raw_nonneg h')
    (report T.cut.1.1 T.cut.1.2) (shifted T.cut) z
  exact ⟨mul_nonneg he (Match.bills (raw_nonneg h) _ _),
    mul_nonneg he (Match.bills (raw_nonneg h') _ _)⟩

theorem Block.paired (T : Block p v w q r) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    moment T.A T.B t = blockH p v w q r t T.cut := by
  have he := Match.lift_overlap (raw_nonneg h) (raw_nonneg {h with recur := hw})
    (report T.cut.1.1 T.cut.1.2) (shifted T.cut) ht
  simp only [shared,shifted_mass] at he
  exact he

variable {I : Type} [Fintype I] [DecidableEq I]

theorem menu_product (T : I → Block p v w q r) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    moment (Match.product fun i => (T i).A) (Match.product fun i => (T i).B) t =
      ∏ i, blockH p v w q r t (T i).cut := by
  refine (Match.product_overlap (a := fun i => (T i).A) (b := fun i => (T i).B)
    (fun i x => ((T i).nn h hw x).1) (fun i x => ((T i).nn h hw x).2) t).trans ?_
  exact prod_congr rfl fun i _ => (T i).paired h hw ht

theorem menu_left (T : I → Block p v w q r) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (f : (∀ i, Trial (T i).width) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ z : ∀ i, (T i).Input, Match.product (fun i => (T i).A) z *
      f (fun i => (z i).2.1)) ≤ ∑ y, Match.product (fun i => @raw (T i).width p v q r) y*f y :=
  Match.product_dom (a := fun i => (T i).A) (b := fun i => @raw (T i).width p v q r)
    (fun i x => ((T i).nn h hw x).1) (fun _ => raw_nonneg h) (fun _ z => z.2.1)
    (fun i => Match.left_dom (raw_nonneg h) (raw_nonneg {h with recur := hw})
      (report (T i).cut.1.1 (T i).cut.1.2) (shifted (T i).cut)) f hf

theorem menu_right (T : I → Block p v w q r) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (f : (∀ i, Trial (T i).width) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ z : ∀ i, (T i).Input, Match.product (fun i => (T i).B) z *
      f (fun i => (z i).2.2)) ≤ ∑ y, Match.product (fun i => @raw (T i).width p w q r) y*f y :=
  Match.product_dom (a := fun i => (T i).B) (b := fun i => @raw (T i).width p w q r)
    (fun i x => ((T i).nn h hw x).2) (fun _ => raw_nonneg {h with recur := hw}) (fun _ z => z.2.2)
    (fun i => Match.right_dom (raw_nonneg h) (raw_nonneg {h with recur := hw})
      (report (T i).cut.1.1 (T i).cut.1.2) (shifted (T i).cut)) f hf

end
end RenewalQEC.Distance.Surface.Square
