import RenewalQEC.GMixRecord

/-! # G.5. Exact symmetry of the conditional product measure -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {m : ℕ} {p v w q r : ℝ}

theorem mix_product (p v w q r : ℝ) (s : Pair m) :
    raw p v q r (mix s).1 * raw p w q r (mix s).2 =
      raw p v q r s.1 * raw p w q r s.2 := by
  unfold raw
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ u, localLaw p v r u (s.1.1 u)),
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  refine congrArg₂ (· * ·) (prod_congr rfl fun u _ => ?_) (prod_congr rfl fun i _ => ?_)
  · by_cases hc : u.2 = center m
    · exact congrArg₂ (· * ·)
        (congrArg (localLaw p v r u) (same_seed s true (.inr hc)))
        (congrArg (localLaw p w r u) (same_seed s false (.inr hc)))
    by_cases hl : Linked s u <;> simp [mix,localLaw,hc,hl,mul_comm]
  · by_cases h : live s i.1 <;> simp [mix,h,mul_comm]

def restricted (p v q r : ℝ) (o : Out m) (s : Trial m) :=
  if outcome s = o then raw p v q r s else 0

def kernel (p v w q r : ℝ) (o : Out m) (s : Pair m) :=
  restricted p v q r o s.1 * restricted p w q r (opposite o) s.2 /
    (mass p v q r o * mass p w q r (opposite o))

theorem kernel_symmetry (p v w q r : ℝ) (o : Out m) (s : Pair m) :
    kernel p v w q r o (mix s) = kernel p v w q r o s := by
  have he : (outcome (mix s).1 = o ∧ outcome (mix s).2 = opposite o) ↔
      (outcome s.1 = o ∧ outcome s.2 = opposite o) := by
    refine ⟨fun h => ?_,fun h => mix_outcome h.1 h.2⟩
    simpa only [mix_twice s] using mix_outcome h.1 h.2
  unfold kernel restricted
  rw [ite_mul,ite_mul,zero_mul,zero_mul,mul_ite,mul_ite,mul_zero,mul_zero,
    ← ite_and,← ite_and]
  simp only [he,mix_product]

theorem kernel_nonneg (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (o : Out m) (s : Pair m) : 0 ≤ kernel p v w q r o s := by
  have h' : Params p w q r := {h with recur := hw}
  exact div_nonneg (mul_nonneg (ite_nonneg (raw_nonneg h _) le_rfl)
    (ite_nonneg (raw_nonneg h' _) le_rfl)) (mul_nonneg (mass_nonneg h _) (mass_nonneg h' _))

theorem kernel_one {o : Out m}
    (ha : 0 < mass p v q r o) (hb : 0 < mass p w q r (opposite o)) :
    ∑ s : Pair m, kernel p v w q r o s = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [kernel,← sum_div,← mul_sum,← sum_mul]
  exact div_self (mul_pos ha hb).ne'

theorem kernel_supported {o : Out m} {s : Pair m}
    (hs : kernel p v w q r o s ≠ 0) :
    outcome (coupled s).1 = o ∧ outcome (coupled s).2 = opposite o := by
  have ha : outcome s.1 = o := by
    by_contra hn; simp [kernel,restricted,hn] at hs
  have hb : outcome s.2 = opposite o := by
    by_contra hn; simp [kernel,restricted,hn] at hs
  exact ⟨ha,(mix_outcome ha hb).2⟩

end
end RenewalQEC.Distance.Surface.Square
