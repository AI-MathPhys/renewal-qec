import RenewalQEC.GForwardLine

/-! # G.4. Finite horizons from arbitrary nonnegative initial vectors -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ}
variable {v w q r t u a b c : ℝ}

def value (n : ℕ) (v w q r t : ℝ) (x y : Vec) :=
  ∑ z : Word n, Surface.weight t (future v q r z x) (future w q r (flip z) y)

theorem future_nn (hv : Valid v q r) (z : Word n) {x : Vec} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ future v q r z x :=
  sum_nonneg fun _ _ => mul_nonneg (hx _) (factors_nn hv _ _)

theorem future_mono (hv : Valid v q r) (z : Word n) {x y : Vec} (h : ∀ i, x i ≤ y i) :
    future v q r z x ≤ future v q r z y :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (h _) (factors_nn hv _ _)

theorem value_nn (hv : Valid v q r) (hw : Valid w q r) (n : ℕ) (t : ℝ)
    {x y : Vec} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ value n v w q r t x y :=
  sum_nonneg fun _ _ => mul_nonneg (rpow_nonneg (future_nn hv _ hx) _)
    (rpow_nonneg (future_nn hw _ hy) _)

theorem value_mono (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) (n : ℕ)
    {x y x' y' : Vec} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ha : ∀ i, x i ≤ x' i) (hb : ∀ i, y i ≤ y' i) :
    value n v w q r t x y ≤ value n v w q r t x' y' :=
  sum_le_sum fun _ _ => power_mono (future_nn hv _ hx) (future_nn hw _ hy)
    (future_mono hv _ ha) (future_mono hw _ hb) ht

theorem value_scale (hv : Valid v q r) (hw : Valid w q r) (t : ℝ) (n : ℕ)
    {x y : Vec} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    value n v w q r t (fun i => a*x i) (fun i => b*y i) =
      Surface.weight t a b * value n v w q r t x y := by
  have hs (v c : ℝ) (z : Word n) (u : Vec) :
      future v q r z (fun i => c*u i) = c*future v q r z u := by
    simp only [future,mul_assoc,mul_sum]
  unfold value
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [hs,hs,Graph.merge ha hb (future_nn hv z hx) (future_nn hw (flip z) hy)]

theorem value_zero (v w q r t : ℝ) (x y : Vec) :
    value 0 v w q r t x y = Surface.weight t (∑ i, x i) (∑ i, y i) := by
  simp [value,future_nil,Word]

theorem flip_cons (z : Symbol) (s : Word n) :
    flip (Fin.cons z s) = Fin.cons (reverse z) (flip s) := by
  funext i
  cases i using Fin.cases <;> simp [flip,reverse]

theorem value_next (v w q r t : ℝ) (x y : Vec) (n : ℕ) :
    value (n+1) v w q r t x y =
      ∑ z, value n v w q r t (forward v q r z x) (forward w q r (reverse z) y) := by
  unfold value
  rw [← (Fin.consEquiv (n := n) (fun _ => Symbol)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => sum_congr rfl fun s _ => ?_
  change Surface.weight t (future v q r (Fin.cons z s) x)
    (future w q r (flip (Fin.cons z s)) y) = _
  rw [flip_cons,future_cons,future_cons]

end
end RenewalQEC.Distance.Surface.Line.Grid
