import RenewalQEC.GRectSwap

/-! # G.5. Adding the same exterior preserves the three-bit report differences -/
namespace RenewalQEC.Distance.Surface.Square.Rect
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m k : ℕ} {p v w q r t : ℝ}

def emptyTrial (m : ℕ) : Trial m := (fun _ => (flat 2 false,false), fun _ => false)
def trim (k : ℕ) (s : Trial m) := fill k s (emptyTrial m)

theorem flux_fill (k : ℕ) (x y z : Trial m) (a : Axis m) (i : ℕ) (b : Fin (m+1)) (u : TimeSlot) :
    flux (fill k x z) (fill k y z) a i b u = flux (trim k x) (trim k y) a i b u := by
  rw [flux,flux,crossRow_eq,crossRow_eq]
  apply congrArg (fun f => stripeSign f i b)
  funext j
  simp only [dataRow,trim,fill]
  split <;> simp

theorem read_fill (k : ℕ) (x y z : Trial m) (g : Gate m) (u : TimeSlot) :
    readDiff (fill k x z) (fill k y z) g u = readDiff (trim k x) (trim k y) g u := by
  cases u with
  | none => rfl
  | some t =>
    simp only [readDiff,readAt,trim,fill]
    split <;> simp

theorem shifted_half {x y : Trial m} {a : Axis m} {i : ℕ} {u : Vector3 m}
    (h : ∀ b t, flux x y a i b t = paritySign (entry (u b) t)) :
    half x i a = fun b => plus (u b) (half y i a b) := by
  funext b
  have hh (t : TimeSlot) :
      entry (half x i a b) t = entry (plus (u b) (half y i a b)) t := by
    apply sign_inj
    have he (d e : Site 2) : entry (plus d e) t = (entry d t ^^ entry e t) := by cases t <;> rfl
    rw [he,paritySign_xor,← h b t,flux,crossRow,← half_exact,← half_exact,
      mul_assoc,paritySign_sq,mul_one]
  exact Prod.ext (funext fun t => hh (some t)) (hh none)

theorem match_fill (k : ℕ) (c : Choice m) (x y z : Trial m)
    (he : report c.1.1 c.1.2 (trim k x) = shifted c (trim k y)) :
    report c.1.1 c.1.2 (fill k x z) = shifted c (fill k y z) := by
  obtain ⟨hu,hl,hi⟩ := paired_flux he
  refine Prod.ext ?_ (Prod.ext (shifted_half (u := c.2.1) ?_) (shifted_half (u := c.2.2) ?_))
  · funext g t
    simp only [report,shifted,shift,inside]
    split
    · rename_i hg
      apply (same_reading _ _ _ _).mpr
      rw [flux_fill,flux_fill,read_fill]
      exact hi g hg.1 hg.2 t
    rfl
  · intro b t; rw [flux_fill];exact hu b t
  intro b t; rw [flux_fill];exact hl b t


end
end RenewalQEC.Distance.Surface.Square.Rect
