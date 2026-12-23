import RenewalQEC.GRoundedCell

/-! # G.4. Four interpolation fractions, a row test and the exact graph bound -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}

variable (R : Rounded)

def coefficient (R : Rounded) (x a b c d : ℝ) :=
  R.op (R.op (R.op (R.op (x*a)*b)*c)*d)

theorem coefficient_error {A B C D : ℝ} (hx : Within (6*unit) x y)
    (ha : Within (20*unit) A a) (hb : Within (20*unit) B b)
    (hc : Within (20*unit) C c) (hd : Within (20*unit) D d) :
    Within (90*unit) (coefficient R x A B C D) (a*b*(c*d)*y) := by
  have h1 := hx.mul ha
  have h2 := ((R.round h1.left).trans h1).mul hb
  have h3 := ((R.round h2.left).trans h2).mul hc
  have h4 := ((R.round h3.left).trans h3).mul hd
  rw [show a*b*(c*d)*y = y*a*b*c*d by ring]
  exact ((R.round h4.left).trans h4).widen (by linarith)

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] {t : ℝ}

/-- A row may be enumerated in any order, including zero coefficients.
The vector entries and the divisor are the represented positive test values. -/
structure Computed (G : Graph I J) (t : ℝ) (z : I → ℝ) (i : I) (y : ℝ) : Prop where
  row : ∃ (n : ℕ) (A B Z : ℕ → ℝ), n ≤ 128 ∧
    (∀ j < n, Within (90*unit) (A j) (B j)) ∧ (∀ j < n, 0 ≤ Z j) ∧
    (∑ j ∈ range n, B j*Z j) = G.step t z i ∧
    y = R.op (accum R (fun j => R.op (A j*Z j)) n / z i)

omit [Fintype I] [Nonempty I] in
theorem row_padded {G : Graph I J} {z : I → ℝ} {i : I}
    (hp : 0 < z i) (h : Computed R G t z i y) :
    G.step t z i/z i ∈ Set.Icc (y*(1-0.000000001)) (y*(1+0.000000001)) := by
  obtain ⟨n,A,B,Z,hn,hc,hz,hs,rfl⟩ := h.row
  rw [← hs]
  have he := row_error R A B Z hn (fun j hj => (hc j hj).widen (by linarith [unit_pos])) hz hp
  exact padded (he.widen (by linarith [unit_pos]))

theorem graph_padded {G : Graph I J} {z r : I → ℝ}
    (hp : ∀ i, 0 < z i) (h : ∀ i, Computed R G t z i (r i))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : ∀ i, a ≤ r i*(1-0.000000001)) (hu : ∀ i, r i*(1+0.000000001) ≤ b) :
    G.radius t ∈ Set.Icc a b := by
  refine G.row_bounds hp ha hb fun i => ?_
  have he := row_padded R (hp i) (h i)
  exact ⟨(hl i).trans he.1,he.2.trans (hu i)⟩

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
