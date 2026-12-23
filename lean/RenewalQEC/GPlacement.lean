import RenewalQEC.GWireCap

/-! # G.5. Joint lower bounds from a finite physical placement -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match SuppG
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {M N : ℕ} {p v w q r c t : ℝ}

abbrev Menu (T : I → Block p v w q r) := ∀ i, (T i).Input

def compatible (T : I → Block p v w q r) (x y : ∀ i, Trial (T i).width) : Prop :=
  ∀ i, report (T i).cut.1.1 (T i).cut.1.2 (x i) = shifted (T i).cut (y i)

structure Placement (T : I → Block p v w q r) (M N : ℕ) (c : ℝ) where
  left : Wiring M (fun i => (T i).width)
  right : Wiring M (fun i => (T i).width)
  first : left.validAt p v q r c
  second : right.validAt p w q r c
  countL : left.cost ≤ N
  countR : right.cost ≤ N
  agrees : ∀ x y, compatible T x y → ∀ s,
    outcome (right.emit (s,y)) = opposite (outcome (left.emit (s,x)))

variable {T : I → Block p v w q r}

def Placement.output (D : Placement T M N c) (z : Menu T) (s : Trial M) :=
  outcome (D.left.emit (s,fun i => (z i).2.1))

def Lwt (T : I → Block p v w q r) := product (fun i => (T i).A)
def Rwt (T : I → Block p v w q r) := product (fun i => (T i).B)

set_option synthInstance.maxSize 256 in
theorem Placement.caps (D : Placement T M N c) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) (o : Out M) :
    (∑ z, wireKernel p q r D.output z o * (c^N * Lwt T z)) ≤ mass p v q r o ∧
    (∑ z, wireKernel p q r D.output z o * (c^N * Rwt T z)) ≤ mass p w q r (opposite o) := by
  refine ⟨D.left.cap h hc D.first D.countL (Lwt T) (fun z i => (z i).2.1)
    (menu_left T h hw) D.output o o (fun _ _ _ => Iff.rfl),?_⟩
  refine D.right.cap {h with recur := hw} hc D.second D.countR (Rwt T)
    (fun z i => (z i).2.2) (menu_right T h hw) D.output o (opposite o) ?_
  intro z hz s
  have hm : compatible T (fun i => (z i).2.1) (fun i => (z i).2.2) :=
    fun i => (T i).matching (z i) (.inr (prod_ne_zero_iff.mp hz i (mem_univ i)))
  rw [D.agrees _ _ hm s,opposite_twice.injective.eq_iff]
  rfl

set_option synthInstance.maxSize 256 in
theorem Placement.lower (D : Placement T M N c) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    c^N * (∏ i, blockH p v w q r t (T i).cut) ≤ H M p v w q r t := by
  have hl (z : Menu T) : 0 ≤ Lwt T z := product_nn (fun i x => ((T i).nn h hw x).1) z
  have hr (z : Menu T) : 0 ≤ Rwt T z := product_nn (fun i x => ((T i).nn h hw x).2) z
  have h0 := pow_nonneg hc.1 N
  refine le_trans ?_ (channel ht (fun z => mul_nonneg h0 (hl z)) (fun z => mul_nonneg h0 (hr z))
    (wireKernel_nn h D.output) (wireKernel_total _ _ _ D.output)
    (fun o => (D.caps h hw hc o).1) (fun o => (D.caps h hw hc o).2)).1
  rw [← menu_product T h hw ht]
  unfold moment
  rw [mul_sum]
  exact sum_le_sum fun z _ => (scale_weight ht h0 (hl z) (hr z)).ge

set_option synthInstance.maxSize 256 in
theorem Placement.risk (D : Placement T M N c) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c^N * (∑ z, min (a*Lwt T z) (b*Rwt T z)) ≤
      ∑ o : Out M, min (a*mass p v q r o) (b*mass p w q r (opposite o)) := by
  have hl (z : Menu T) : 0 ≤ Lwt T z := product_nn (fun i x => ((T i).nn h hw x).1) z
  have hr (z : Menu T) : 0 ≤ Rwt T z := product_nn (fun i x => ((T i).nn h hw x).2) z
  have h0 := pow_nonneg hc.1 N
  rw [mul_sum]
  simp only [mul_min_of_nonneg _ _ h0]
  refine (channel (t := 0) (by constructor <;> norm_num)
    (fun z => mul_nonneg h0 (mul_nonneg ha (hl z)))
    (fun z => mul_nonneg h0 (mul_nonneg hb (hr z)))
    (wireKernel_nn h D.output) (wireKernel_total _ _ _ D.output)
    (P := fun o => a*mass p v q r o) (Q := fun o => b*mass p w q r (opposite o)) ?_ ?_).2
  · intro o
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.caps h hw hc o).1 ha)
    rw [mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)
  · intro o
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.caps h hw hc o).2 hb)
    rw [mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)

end
end RenewalQEC.Distance.Surface.Square
