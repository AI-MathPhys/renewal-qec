import RenewalQEC.GRestrictedHolder
import RenewalQEC.GTiltSquare

/-! # G.5. Overlap of any two matching reports on the coupled square -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {m : ℕ} {p v w q r t : ℝ} {Y : Type} [Fintype Y] [DecidableEq Y]

def first (p v w q r : ℝ) (z : Out m × Pair m) :=
  mass p v q r z.1 * kernel p v w q r z.1 z.2
def second (p v w q r : ℝ) (z : Out m × Pair m) :=
  mass p w q r (opposite z.1) * kernel p v w q r z.1 z.2

omit [Fintype Y] in
theorem first_bill (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (f : Trial m → Y) (i : Y) :
    bill (first p v w q r) (fun z => f (coupled z.2).1) i = bill (raw p v q r) f i := by
  rw [bill,Fintype.sum_prod_type]
  simpa only [first,mul_ite,mul_one,mul_zero,bill] using
    full_left h hw (fun x => if f x = i then 1 else 0)

omit [Fintype Y] in
theorem second_bill (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (g : Trial m → Y) (i : Y) :
    bill (second p v w q r) (fun z => g (coupled z.2).2) i = bill (raw p w q r) g i := by
  rw [bill,Fintype.sum_prod_type]
  simpa only [second,mul_ite,mul_one,mul_zero,bill] using
    full_right h hw (fun x => if g x = i then 1 else 0)

theorem weight_kernel (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (z : Out m × Pair m) :
    H m p v w q r t * tiltMass m p v w q r t z =
      weight t (first p v w q r z) (second p v w q r z) := by
  have hk := kernel_nonneg h hw z.1 z.2
  change H m p v w q r t * (_ / H m p v w q r t) = _
  rw [mul_div_cancel₀ _ (H_pos h hw ht m).ne',first,second,weight,weight,
    mul_rpow (mass_nonneg h _) hk,mul_rpow (mass_nonneg {h with recur := hw} _) hk,
    mul_mul_mul_comm (_^t) (_^t),← rpow_add_of_nonneg hk ht.1 (sub_nonneg.mpr ht.2),
    show t+(1-t)=1 by ring,rpow_one]

theorem block_compare (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (f g : Trial m → Y)
    (E : Pair m → Prop) [DecidablePred E]
    (he : ∀ (s : Pair m) (o : Out m), outcome s.1 = o → outcome s.2 = opposite o →
      E s → f s.1 = g s.2) :
    H m p v w q r t * (∑ z : Out m × Pair m, if E (coupled z.2) then
      tiltMass m p v w q r t z else 0) ≤
      ∑ i, commonWeight t (bill (raw p v q r) f i) (bill (raw p w q r) g i) := by
  have hp (z : Out m × Pair m) : 0 ≤ first p v w q r z :=
    mul_nonneg (mass_nonneg h _) (kernel_nonneg h hw _ _)
  have hq (z : Out m × Pair m) : 0 ≤ second p v w q r z :=
    mul_nonneg (mass_nonneg {h with recur := hw} _) (kernel_nonneg h hw _ _)
  have hs (z : Out m × Pair m) : 0 < first p v w q r z ↔ 0 < second p v w q r z := by
    rcases (kernel_nonneg h hw z.1 z.2).eq_or_lt with hz|hz
    · simp [first,second,← hz]
    simpa only [first,second,mul_pos_iff_of_pos_right hz] using common_support h hw z.1
  have hb := coupled_holder hp hq hs ht (fun z => E (coupled z.2))
    (fun z => f (coupled z.2).1) (fun z => g (coupled z.2).2)
    (by
      intro z hz hE
      have hk := (mul_ne_zero_iff.mp hz.ne').2
      obtain ⟨hl,hr⟩ := kernel_supported hk
      exact he _ _ hl hr hE)
  simp only [first_bill h hw,second_bill h hw] at hb
  simpa only [mul_sum,mul_ite,mul_zero,weight_kernel h hw ht] using hb

end
end RenewalQEC.Distance.Surface.Square
