import RenewalQEC.GRoundedPower
import RenewalQEC.GCornerMesh

/-! # G.4. Error bounds for the ordinary and rationalized interpolation fractions -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}

variable (R : Rounded)

/-- The numerator is the nonnegative integer distance checked before conversion.
The factors n and j² are exactly representable. -/
def gapOp (R : Rounded) (a b n j D : ℝ) :=
  let s := R.op (√(R.op (R.op a/R.op b)))
  R.op (R.op D/R.op (R.op (R.op (s*n)*n)+j^2))

theorem gap_error {n j : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hd : 0 ≤ d) :
    Within (9*unit) (gapOp R a b n j d) (d/(√(a/b)*n*n+j^2)) := by
  have hu := unit_pos
  have h1 := (rounded_div R ha.le hb).sqrt
  have h2 := (R.round h1.left).trans h1
  have h3 := h2.mul (Within.exact hn.le)
  have h4 := ((R.round h3.left).trans h3).mul (Within.exact hn.le)
  have h5 := ((R.round h4.left).trans h4).widen (show _ ≤ 5*unit by linarith)
  have h6 := h5.add ((Within.exact (sq_nonneg j)).widen (by positivity))
  have h7 := (R.round h6.left).trans h6
  have h8 := (R.round hd).div h7 (by positivity)
  exact ((R.round h8.left).trans h8).widen (by linarith)

def fractionOp (R : Rounded) (l r : ℝ) (i : Bool) :=
  R.op ((if i then l else r)/R.op (l+r))

theorem fraction_error {L H : ℝ} (hl : Within (9*unit) L a)
    (hr : Within (9*unit) H b) (hp : 0 < a+b) (i : Bool) :
    Within (20*unit) (fractionOp R L H i) (fraction a b i) := by
  have hn : Within (9*unit) (if i then L else H) (if i then a else b) :=
    by split <;> assumption
  have hs := hl.add hr
  have hh := hn.div ((R.round hs.left).trans hs) hp
  exact ((R.round hh.left).trans hh).widen (by linarith)

theorem ordinary_error (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) (i : Bool) :
    Within (20*unit) (fractionOp R (R.op a) (R.op b) i) (fraction a b i) :=
  fraction_error R ((R.round ha).widen (by linarith [unit_pos]))
    ((R.round hb).widen (by linarith [unit_pos])) hp i

theorem powered_error {n j l r : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hp : 0 < l/(√(a/b)*n*n+j^2)+r/(√(a/b)*n*n+(j+1)^2)) (i : Bool) :
    Within (20*unit) (fractionOp R (gapOp R a b n j l) (gapOp R a b n (j+1) r) i)
      (fraction (l/(√(a/b)*n*n+j^2)) (r/(√(a/b)*n*n+(j+1)^2)) i) :=
  fraction_error R (gap_error R ha hb hn hl) (gap_error R ha hb hn hr) hp i

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
