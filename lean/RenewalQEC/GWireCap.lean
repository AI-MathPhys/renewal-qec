import RenewalQEC.GWireDom

/-! # G.5. From a wiring and a submeasure on paired trials to an output cap -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I Z : Type} [Fintype I] [DecidableEq I]
    {M : ℕ} {n : I → ℕ} {p v q r c : ℝ}

def wireKernel (p q r : ℝ) (f : Z → Trial M → Out M) (z : Z) (o : Out M) :=
  ∑ s, if f z s = o then raw p 0.03 q r s else 0

theorem wireKernel_nn (h : Params p v q r) (f : Z → Trial M → Out M) (z : Z) (o : Out M) :
    0 ≤ wireKernel p q r f z o := sum_nonneg fun _ _ =>
  ite_nonneg (raw_nonneg (v := 0.03) {h with recur := by constructor <;> norm_num} _) le_rfl

theorem wireKernel_total (p q r : ℝ) (f : Z → Trial M → Out M) (z : Z) :
    ∑ o, wireKernel p q r f z o = 1 := by
  unfold wireKernel
  rw [sum_comm]
  simp [raw_one]

variable [Fintype Z]

theorem Wiring.cap (w : Wiring M n) (h : Params p v q r) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hl : w.validAt p v q r c) {N : ℕ} (hn : w.cost ≤ N)
    (a : Z → ℝ) (g : Z → ∀ i, Trial (n i))
    (ha : ∀ u : (∀ i, Trial (n i)) → ℝ, (∀ y, 0 ≤ u y) →
      ∑ z, a z * u (g z) ≤ ∑ y, product (fun i => @raw (n i) p v q r) y * u y)
    (f : Z → Trial M → Out M) (o y : Out M)
    (he : ∀ z, a z ≠ 0 → ∀ s, f z s = o ↔ outcome (w.emit (s,g z)) = y) :
    (∑ z, wireKernel p q r f z o * (c^N * a z)) ≤ mass p v q r y := by
  let t (s : Trial M) := if outcome s = y then (1:ℝ) else 0
  have ht (s : Trial M) : 0 ≤ t s := ite_nonneg zero_le_one le_rfl
  let u (x : ∀ i, Trial (n i)) := ∑ s, raw p 0.03 q r s * t (w.emit (s,x))
  have hu (x) : 0 ≤ u x := sum_nonneg fun _ _ =>
    mul_nonneg (raw_nonneg (v := 0.03) {h with recur := by constructor <;> norm_num} _) (ht _)
  have heq : (∑ z, wireKernel p q r f z o * (c^N * a z)) = c^N*(∑ z, a z*u (g z)) := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : a z = 0
    · simp [hz]
    have hr : wireKernel p q r f z o = u (g z) := by simp [wireKernel,he z hz,u,t]
    rw [hr]; ring
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (ha u hu) (pow_nonneg hc.1 _)).trans ?_
  have hd := w.dom h hc hl hn t ht
  rw [Fintype.sum_prod_type,sum_comm] at hd
  convert hd using 1
  · simp only [u,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
    unfold bankLaw
    ring
  · simp [mass,t]

end
end RenewalQEC.Distance.Surface.Square
