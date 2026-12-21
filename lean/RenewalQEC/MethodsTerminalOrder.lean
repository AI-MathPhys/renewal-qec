import RenewalQEC.TerminalReadoutCSS

/-! # A.5. Explicit cost-m estimate under destructive readout -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace TerminalOrder

variable {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)


abbrev History (n K : ℕ) := (Fin n → Fin (K + 1) → Bool) × Finset (Fin n)

def thin (K : ℕ) : Finset (History n K) :=
  Finset.univ.filter fun T => isCSSDeadTimeTraj T.1 ∧
    trajWeight T.1 + T.2.card ≤ C.halfDist ∧
    C.syndrome (effTerminalErr T.1 T.2) = C.syndrome P.R

def contribution (K : ℕ) (c p v q : ℝ) : ℝ :=
  ∑ T ∈ thin C P K, multiWordProb p (cssDeadTimeRet K v) T.1 * termReadoutProb (c*p) T.2 *
    noisyReadoutProb q (effCumSyndromeRecord C T.1 T.2) (termWitnessRecord C P K)

/-- Explicit bound for all histories of cost at most m across all classes.
The constant is independent of the physical parameters p, q and v. -/
theorem bound (hK : 2 ≤ K) {c p v q : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1) (hcp : c*p ≤ 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ contribution C P K c p v q ∧
    contribution C P K c p v q ≤
      ((thin C P K).card : ℝ) * (max 1 c)^n * (p^C.halfDist * q^K) := by
  constructor
  · exact Finset.sum_nonneg fun T _ => mul_nonneg
      (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp hpK hv.1 hv.2 _)
        (termReadoutProb_nonneg (mul_nonneg hc hp) hcp _))
      (noisyReadoutProb_nonneg hq.1 hq.2 _ _)
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun T hT => ?_
  obtain ⟨hadm,hw,hs⟩ := (Finset.mem_filter.mp hT).2
  have he : trajWeight T.1 + T.2.card = C.halfDist :=
    le_antisymm hw ((card_ge_halfDist_of_syndrome_R C P hs).trans
      ((card_symmDiff_le_add (terminalErr T.1) T.2).trans
        (Nat.add_le_add_right (card_terminalErr_le_trajWeight hK hadm) _)))
  have hfl := term_weightM_interFlipCount_ge C P hK hadm he hs
  have htr := mul_le_mul (multiWordProb_cssDeadTime_le_pow hK hp hpK hv.1 hv.2 T.1)
    (termReadoutProb_le_pow (mul_nonneg hc hp) hcp T.2)
    (termReadoutProb_nonneg (mul_nonneg hc hp) hcp _) (pow_nonneg hp _)
  rw [mul_pow, ← mul_assoc, mul_comm (p ^ trajWeight T.1), mul_assoc, ← pow_add, he] at htr
  have hcd : c ^ T.2.card ≤ (max 1 c)^n :=
    (pow_le_pow_left₀ hc (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by simpa using Finset.card_le_univ T.2))
  rw [← mul_assoc]
  refine mul_le_mul (htr.trans (mul_le_mul_of_nonneg_right hcd (pow_nonneg hp _))) ?_
    (noisyReadoutProb_nonneg hq.1 hq.2 _ _) (by positivity)
  unfold noisyReadoutProb
  split_ifs
  · exact (mul_le_of_le_one_right (pow_nonneg hq.1 _)
      (pow_le_one₀ (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1))).trans
      (pow_le_pow_of_le_one hq.1 hq.2 hfl)
  · exact pow_nonneg hq.1 _

theorem negligible (hK : 2 ≤ K) {c : ℝ} {p q v : ℕ → ℝ} (hc : 0 ≤ c)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hv : ∀ᶠ j in atTop, v j ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ᶠ j in atTop, q j ∈ Set.Icc (0 : ℝ) 1)
    (hr : Tendsto (fun j => q j ^ K / p j) atTop (𝓝 0)) :
    Tendsto (fun j => contribution C P K c (p j) (v j) (q j) / p j ^ (C.halfDist+1))
      atTop (𝓝 0) := by
  let B := ((thin C P K).card : ℝ) * (max 1 c)^n
  have ht : Tendsto (fun j => B * (q j ^ K / p j)) atTop (𝓝 0) := by
    simpa using hr.const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  all_goals
    filter_upwards [hp,hv,hq,(hp0.const_mul ((K : ℝ)+1)).eventually_lt_const (by simp : _ < (1:ℝ)),
      (hp0.const_mul c).eventually_lt_const (by simp : _ < (1:ℝ))] with j hj hvj hqj hKj hcj
    obtain ⟨h0,h1⟩ := bound C P hK hc hj.le hKj.le hcj.le hvj hqj
  · exact div_nonneg h0 (pow_pos hj _).le
  · apply (div_le_div_of_nonneg_right h1 (pow_pos hj _).le).trans_eq
    change B * (p j ^ C.halfDist * q j ^ K) / p j ^ (C.halfDist+1) = _
    rw [pow_succ]
    field_simp

end TerminalOrder

end
end RenewalQEC.Methods
