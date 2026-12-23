import RenewalQEC.GRectLift

/-! # G.5. The exposed rectangle is dominated by its full-width cut -/
namespace RenewalQEC.Distance.Surface.Square.Rect
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m k : ℕ} {p v w q r t : ℝ}

def score (p v w q r t : ℝ) (k : ℕ) (c : Choice m) :=
  shared (bill (raw p v q r) (fun x => report c.1.1 c.1.2 (trim k x)))
    (bill (raw p w q r) (fun x => shifted c (trim k x))) t

theorem push {I : Type} [DecidableEq I] (k : ℕ) (p v w q r : ℝ) (f : Trial m → I) (i : I) :
    (∑ z, raw p w q r z * ∑ x, raw p v q r x *
      (if f (fill k x z) = i then 1 else 0)) = bill (raw p v q r) f i := by
  simpa only [mul_ite,mul_one,mul_zero,bill] using
    fresh (p := p) (v := v) (w := w) (q := q) (r := r) k (fun x => if f x = i then 1 else 0)

theorem le_cut (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (c : Choice m) :
    score p v w q r t k c ≤ blockH p v w q r t c := by
  have hh := lift (X := Trial m) (I := Report m) (Y := Trial m) (raw_nonneg h) (raw_nonneg {h with recur := hw}) (raw_nonneg h)
    (raw_one m _ _ _ _) ht (f := fun x => report c.1.1 c.1.2 (trim k x))
    (g := fun y => shifted c (trim k y)) (fun x z => report c.1.1 c.1.2 (fill k x z))
    (fun y z => shifted c (fill k y z)) (match_fill k c)
    (push k p v v q r (report c.1.1 c.1.2)) (push k p w v q r (shifted c))
  simp only [shared,shifted_mass] at hh
  exact hh

theorem full (x : Trial m) : trim m x = x := by
  have hc (j : Axis m) : col m m j := by unfold col;omega
  have hm (g : Gate m) : meets m g := by
    obtain ⟨j,hj⟩ : ∃ j : Axis m, bucket g.1 j = g.2 := by
      use ⟨2*g.2.val,by omega⟩
      rw [bucket_iff]
      simp only
      omega
    exact ⟨j,hc j,hj⟩
  simp [trim,fill,hc,hm]

theorem full_score (p v w q r t : ℝ) (c : Choice m) :
    score p v w q r t m c = blockH p v w q r t c := by
  simp only [score,full,shared,shifted_mass]
  rfl

def edgeSupport (k i : ℕ) (a : Vector3 m) :=
  ∀ j, a j ≠ (flat 2 false,false) → ∃ x : Axis m, col m k x ∧ groupAt i x = j

theorem full_support (i : ℕ) (a : Vector3 m) : edgeSupport m i a := by
  intro j _
  use ⟨2*j.val,by omega⟩
  simp only [col,groupAt,Fin.ext_iff]
  omega


end
end RenewalQEC.Distance.Surface.Square.Rect
