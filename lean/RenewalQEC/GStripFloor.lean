import RenewalQEC.GStripPair

/-! # G.5. The exact column floor despite imperfect terminal readout -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

theorem word_cost (h : Good p v q r) (a b : Bool) :
    0.03 * bern r b ≤ measured 0.03 v r (word a b) := by
  have h0 := h.recur.1
  have h1 := h.recur.2
  have hr := h.late.1
  have hs := h.late.2
  have he : word a b = (Line.masks (if a then 1 else 0),a ^^ b) := by cases a <;> rfl
  rw [he,Line.read_rows]
  cases a <;> cases b <;> norm_num [Line.rows,bern] <;>
    nlinarith [mul_nonneg hr (sub_nonneg.mpr h1),mul_nonneg hr h0]

def outsideMass (s : Region m) (p v q r : ℝ) (z : RestTrial m) :=
  (∏ i, bern r (z.1 i)) * (∏ i : Outer m, law s p v r i.val (z.2.1 i)) *
    ∏ i, bern q (z.2.2 i)

theorem outside_one (s : Region m) (p v q r : ℝ) :
    ∑ z, outsideMass s p v q r z = 1 := by
  simp only [Fintype.sum_prod_type,outsideMass,← mul_sum,← sum_mul,noise_one,mul_one]
  rw [← Fintype.prod_sum (fun i : Outer m => law s p v r i.val),
    ← Fintype.prod_sum (fun _ : Axis m => bern r)]
  simp [law_one,bern]

theorem lower_cost (h : Good p v q r) (s : Region m) (a : Bool) (z : RestTrial m) :
    0.03^(2*m+1) * outsideMass s p v q r z ≤ weightAt s p v q r (inject a z) := by
  have he : (∏ i : Axis m, (0.03:ℝ)*bern r (z.1 i)) =
      0.03^(2*m+1)*(∏ i, bern r (z.1 i)) := by
    rw [prod_mul_distrib]; simp [Axis]
  unfold weightAt outsideMass
  rw [← (extend Column.mid mid_inj).prod_comp,Fintype.prod_sum_type,
    ← mul_assoc,← mul_assoc,← he]
  have ho (u : Outer m) : extend Column.mid mid_inj (.inr u) = u.val := rfl
  simp only [left,ho,mid_law,injected_off]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun _ _ => law_nn h _ _ _)) (flips_nonneg h.early _)
  refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
  · refine mul_nonneg (by norm_num) ?_
    cases z.1 i
    · exact sub_nonneg.mpr (by linarith [h.late.2])
    exact h.late.1
  change _ ≤ measured _ _ _ ((inject a z).1 (i,center m))
  rw [injected_mid]
  exact word_cost h a _

theorem oracle_floor (h : Good p v q r) (s : Region m) :
    0.03^(2*m+1) ≤ bayesRisk (table s p v q r) := by
  have he := logical_floor (weight_nn h s) observedBits target (inject false) (inject true)
    (injection false) (injection true) apart same_record opposite_class _
    (lower_cost h s false) (lower_cost h s true)
  rwa [← mul_sum,outside_one,mul_one] at he

end
end RenewalQEC.Distance.Surface.Square.Strip
