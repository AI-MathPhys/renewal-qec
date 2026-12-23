import RenewalQEC.GGridHorizon

/-! # G.4. Ordinary-coordinate interpolation by a finite mixture -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ}
variable {v w q r t u a b c : ℝ}

variable {I : Type} [Fintype I] {x y : Vec} {f g : I → Vec} {d : I → ℝ}

theorem linear_future (v q r : ℝ) (z : Word n)
    (he : ∀ i, x i = ∑ j, d j * f j i) :
    future v q r z x = ∑ j, d j * future v q r z (f j) := by
  simp only [future,he,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

theorem interpolate_lower (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT)
    (hd : ∀ j, 0 ≤ d j) (hf : ∀ j i, 0 ≤ f j i) (hg : ∀ j i, 0 ≤ g j i)
    (hx : ∀ i, x i = ∑ j, d j * f j i) (hy : ∀ i, y i = ∑ j, d j * g j i) (n : ℕ) :
    (∑ j, d j * value n v w q r t (f j) (g j)) ≤ value n v w q r t x y := by
  simp only [value,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [linear_future _ _ _ _ hx,linear_future _ _ _ _ hy]
  refine le_trans ?_ (holder ht (fun j => mul_nonneg (hd j) (future_nn hv z (hf j)))
    (fun j => mul_nonneg (hd j) (future_nn hw (flip z) (hg j))))
  refine sum_le_sum fun j _ => ?_
  exact (Match.scale_weight ht (hd j) (future_nn hv z (hf j))
    (future_nn hw (flip z) (hg j))).symm.le

/-- A common positive base for a pair of ordinary interpolations. -/
theorem lower_scaled (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT)
    (hd : ∀ j, 0 ≤ d j) (hf : ∀ j i, 0 ≤ f j i) (hg : ∀ j i, 0 ≤ g j i)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, x i = a * ∑ j, d j * f j i) (hy : ∀ i, y i = b * ∑ j, d j * g j i)
    (n : ℕ) :
    (∑ j, d j * Surface.weight t a b * value n v w q r t (f j) (g j)) ≤
      value n v w q r t x y := by
  have h1 (i) : 0 ≤ ∑ j, d j * f j i := sum_nonneg fun j _ => mul_nonneg (hd j) (hf j i)
  have h2 (i) : 0 ≤ ∑ j, d j * g j i := sum_nonneg fun j _ => mul_nonneg (hd j) (hg j i)
  rw [funext hx,funext hy,value_scale hv hw t n h1 h2 ha hb]
  have he := interpolate_lower hv hw ht hd hf hg
    (x := fun i => ∑ j, d j*f j i) (y := fun i => ∑ j, d j*g j i)
    (fun _ => rfl) (fun _ => rfl) n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he ((le_min ha hb).trans (between ht ha hb).1))
  rw [mul_sum]
  exact sum_le_sum fun j _ => by rw [mul_comm (d j),mul_assoc]

end
end RenewalQEC.Distance.Surface.Line.Grid
