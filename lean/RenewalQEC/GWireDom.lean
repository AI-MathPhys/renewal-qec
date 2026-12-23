import RenewalQEC.GSourceBank

/-! # G.5. Comparison of both coordinate arrays against the true square law -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {M : ℕ} {n : I → ℕ} {p v q r c : ℝ}

set_option synthInstance.maxSize 256 in
theorem Wiring.dom (w : Wiring M n) (h : Params p v q r) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hl : w.validAt p v q r c) {N : ℕ} (hn : w.cost ≤ N)
    (f : Trial M → ℝ) (hf : ∀ y, 0 ≤ f y) :
    c^N * (∑ s, bankLaw p v q r s * f (w.emit s)) ≤ ∑ y, raw p v q r y * f y := by
  have hb (x : Bool) : 0 ≤ bern q x := by
    unfold bern
    split
    · exact h.early.1
    exact sub_nonneg.mpr h.early.2
  have he : (∑ s, bankLaw p v q r s * f (w.emit s)) =
      ∑ y : Fields M n, product (dataWeight p v r) y.1 *
        product (fun _ => bern q) y.2 * f (w.data.run y.1,w.noise.run y.2) := by
    refine Fintype.sum_equiv (flatten M n) _ _ fun s => ?_
    rw [flatten_law]; rfl
  rw [he,Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun y => raw p v q r y*f y)]
  let g (x : History M) := ∑ e : Early M → Bool, product (fun _ => bern q) e * f (x,e)
  have hg (x : History M) : 0 ≤ g x := sum_nonneg fun _ _ =>
    mul_nonneg (product_nn (fun _ => hb) _) (hf _)
  have hd := w.data.dom (dataWeight_one p v r) (dataWeight_nn h) (local_nonneg h)
    hc hl.1 le_rfl g hg
  have hr (x : History M) := w.noise.dom (A := fun _ => bern q)
    (B := fun _ => bern q) (by intro; simp [bern]) (fun _ => hb) (fun _ => hb)
    hc hl.2 le_rfl (fun e => f (x,e)) (fun _ => hf _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.1 hc.2 hn)
    (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg
      (mul_nonneg (product_nn (dataWeight_nn h) _) (product_nn (fun _ => hb) _))
      (hf _))).trans ?_
  rw [Wiring.cost,pow_add,mul_assoc]
  refine le_trans ?_ (hd.trans ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc.1 _)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [mul_assoc,← mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr _) (product_nn (dataWeight_nn h) _)
  · simp only [g,raw,product,mul_sum,mul_assoc,le_refl]

end
end RenewalQEC.Distance.Surface.Square
