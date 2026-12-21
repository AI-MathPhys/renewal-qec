import RenewalQEC.SequentialStopping

/-! # B.4. Adaptive information and expected acquisition cost -/
namespace RenewalQEC.Sequential
noncomputable section
open Filter Topology Real

variable {A S Z D : Type}

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {policy : Policy S D A Z} {P Q : Channel A Z} [Fintype A] [DecidableEq A]

namespace Policy

omit [Fintype A] [DecidableEq A] in
theorem hit_increasing (policy : Policy S D A Z) (P : Channel A Z)
    (e : D → Bool) (st : S) : Monotone (fun n => policy.hit P e n st) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing st with
  | zero =>
    rw [hit,hit]
    cases policy st with
    | inl d => exact le_rfl
    | inr t =>
      obtain ⟨a,k⟩ := t
      exact (mean_range P a (f := fun z => policy.hit P e 0 (k z))
        (fun _ => policy.hit_range _ _ _ _)).1
  | succ n ih =>
    rw [hit,hit]
    cases policy st with
    | inl d => exact le_rfl
    | inr t =>
      obtain ⟨a,k⟩ := t
      have ht (m) := mean_hasSum P a (f := fun z => policy.hit P e m (k z))
        (fun _ => policy.hit_range _ _ _ _)
      exact hasSum_le (fun z => mul_le_mul_of_nonneg_left (ih (k z)) (P.nonneg a z))
        (ht n) (ht (n+1))

end Policy

def efficiency [Nonempty A] (P Q : Channel A Z) (cost : A → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => information P Q a / cost a)

omit [DecidableEq A] in
theorem cost_conversion [Nonempty A] {N cost : A → ℝ} {b : ℝ}
    (hn : ∀ a, 0 ≤ N a) (hc : ∀ a, 0 < cost a)
    (hb : 0 < b) (he : b ≤ ∑ a, N a * information P Q a) :
    0 < efficiency P Q cost ∧ b / efficiency P Q cost ≤ ∑ a, N a * cost a := by
  have hu : b ≤ (∑ a, N a * cost a) * efficiency P Q cost := by
    rw [Finset.sum_mul]
    refine he.trans (Finset.sum_le_sum fun a _ => ?_)
    have hr : information P Q a / cost a ≤ efficiency P Q cost :=
      Finset.le_sup' (fun a => information P Q a / cost a) (Finset.mem_univ a)
    rw [mul_assoc,mul_comm (cost a)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hc a)).mp hr) (hn a)
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun a _ => mul_nonneg (hn a) (hc a).le)
  have hf : 0 < efficiency P Q cost := by
    by_contra! h
    exact (hb.trans_le hu).not_ge (mul_nonpos_of_nonneg_of_nonpos hs h)
  exact ⟨hf,(div_le_iff₀ hf).mpr hu⟩

namespace Tape

variable (T : Tape μ policy P Q)

omit [IsProbabilityMeasure μ] [Fintype A] in
theorem limit_B (e : D → Bool) {y : ℝ} (hy : Tendsto (T.probB e) atTop (𝓝 y)) (n : ℕ) :
    T.probB e n ≤ y := by
  refine ge_of_tendsto hy ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact integral_mono (T.eventB _ _) (T.eventB _ _) (fun _ => policy.hit_increasing Q e _ hk)

theorem information_floor (H : Comparison P Q) (e : D → Bool)
    {x p q : ℝ} {N : A → ℝ} (hq : 0 < q) (h : q < p) (hp : p < 1)
    (hx : Tendsto (T.probA e) atTop (𝓝 x)) (hl : p ≤ x)
    (hy : ∀ n, T.probB e n ≤ q)
    (counts : ∀ a, Tendsto (T.expected a) atTop (𝓝 (N a))) :
    binaryKL p q ≤ ∑ i, N i * information P Q i := by
  obtain ⟨hr,hs,hrs,_⟩ := test_ratios hq h hp
  have hu := T.stopped_test H e hr hs hx hy counts hrs
  have ht := binary_test (x := x) hq h hp (le_refl q)
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl)
    (sub_nonneg.mpr (log_le_log hs hrs.le)))).trans (ht.trans hu)

end Tape

omit [DecidableEq A] in
theorem impossible_zero {p q : ℝ} {N : A → ℝ} (hq : 0 < q) (h : q < p) (hp : p < 1)
    (hz : ∀ a, information P Q a = 0)
    (he : binaryKL p q ≤ ∑ i, N i * information P Q i) : False := by
  simp only [hz,mul_zero,Finset.sum_const_zero] at he
  exact (binary_strict hq h hp).not_ge he

end
end RenewalQEC.Sequential
