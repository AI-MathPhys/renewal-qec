import RenewalQEC.GMixLaw

/-! # G.5. A posterior coupling by switching disconnected components

The kernel draws two independent full trials on a common output fibre.
Its reported histories are coupled by retaining the original left trial
and the switched right trial. The weighted identities include null fibres. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {m : ℕ} {p v w q r : ℝ}

theorem pay {X Y : Type} [Fintype X] [Fintype Y] (a : X → ℝ) (b : Y → ℝ)
    (h : ∀ x, 0 ≤ a x) (hs : 0 < ∑ x, a x → 0 < ∑ y, b y) (f : X → ℝ) :
    (∑ x, a x)*(∑ s : X × Y, a s.1*b s.2/((∑ x, a x)*(∑ y, b y))*f s.1) =
      ∑ x, a x*f x := by
  have hn := sum_nonneg (s := univ) fun x _ => h x
  rcases hn.eq_or_lt with he|hp
  · have hz (x : X) := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun i _ => h i)).mp he.symm x (mem_univ x)
    simp [hz]
  have hb := hs hp
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [← sum_mul,← sum_div,← mul_sum]
  field_simp

theorem posterior_left (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1) (o : Out m)
    (f : Trial m → ℝ) :
    mass p v q r o * (∑ s : Pair m, kernel p v w q r o s*f (coupled s).1) =
      ∑ x, restricted p v q r o x*f x :=
  pay (restricted p v q r o) (restricted p w q r (opposite o))
    (fun _ => ite_nonneg (raw_nonneg h _) le_rfl) (common_support h hw o).mp f

theorem posterior_right (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1) (o : Out m)
    (f : Trial m → ℝ) :
    mass p w q r (opposite o) * (∑ s : Pair m, kernel p v w q r o s*f (coupled s).2) =
      ∑ x, restricted p w q r (opposite o) x*f x := by
  have e := pay (restricted p w q r (opposite o)) (restricted p v q r o)
    (fun _ => ite_nonneg (raw_nonneg {h with recur := hw} _) le_rfl)
    (common_support h hw o).mpr f
  rw [← e]
  congr 1
  rw [← Equiv.sum_comp mix_twice.toPerm (fun s => kernel p v w q r o s*f (coupled s).2)]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun s => ?_
  change kernel p v w q r o (mix s)*f (mix (mix s)).2 = _
  rw [kernel_symmetry,mix_twice s]
  change kernel p v w q r o s*f s.2 =
    restricted p w q r (opposite o) s.2 * restricted p v q r o s.1 /
      (mass p w q r (opposite o) * mass p v q r o)*f s.2
  rw [kernel,mul_comm (restricted p v q r o s.1),mul_comm (mass p v q r o)]

theorem total_pay (p v q r : ℝ) (f : Trial m → ℝ) :
    (∑ o : Out m, ∑ x, restricted p v q r o x*f x) =
      ∑ x, raw p v q r x*f x := by
  rw [sum_comm]
  simp [restricted]

theorem full_left (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1) (f : Trial m → ℝ) :
    (∑ o : Out m, ∑ s : Pair m, mass p v q r o * kernel p v w q r o s*f (coupled s).1) =
      ∑ x, raw p v q r x*f x := by
  simp only [mul_assoc,← mul_sum,posterior_left h hw,total_pay]

theorem full_right (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1) (f : Trial m → ℝ) :
    (∑ o : Out m, ∑ s : Pair m, mass p w q r (opposite o) *
        kernel p v w q r o s*f (coupled s).2) = ∑ x, raw p w q r x*f x := by
  simp only [mul_assoc,← mul_sum,posterior_right h hw]
  exact (Equiv.sum_comp opposite_twice.toPerm
    (fun o => ∑ x, restricted p w q r o x*f x)).trans (total_pay _ _ _ _ _)

end
end RenewalQEC.Distance.Surface.Square
