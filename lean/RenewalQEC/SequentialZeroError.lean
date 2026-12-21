import RenewalQEC.SequentialCalibration

/-! # B.4. At zero type-II error, a positive acceptance probability is impossible

Testing against an arbitrarily large likelihood multiplier precludes a
positive acceptance probability under A at finite expected information.
This handles the infinite binary-divergence endpoint without taking log 0.
-/
namespace RenewalQEC.Sequential
noncomputable section
open Filter Topology Real

variable {A S Z D : Type}

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P Q : Channel A Z} [Fintype A] [DecidableEq A]


theorem Tape.no_false_positive {policy : Policy S D A Z} (T : Tape μ policy P Q)
    (H : Comparison P Q) (e : D → Bool)
    {x : ℝ} {N : A → ℝ} (hx : Tendsto (T.probA e) atTop (𝓝 x))
    (hy : ∀ n, T.probB e n ≤ 0)
    (counts : ∀ a, Tendsto (T.expected a) atTop (𝓝 (N a))) :
    x ≤ 0 := by
  by_contra! hp
  let J := ∑ a, N a * information P Q a
  have hJ : 0 ≤ J := Finset.sum_nonneg fun i _ =>
    mul_nonneg (ge_of_tendsto' (counts i) (T.expected_nn i)) (info_nonnegative H i)
  let u := (J+1)/x
  have hu : 0 < u := by unfold u; positivity
  have hf := T.stopped_test H e (exp_pos u) zero_lt_one hx hy counts (one_lt_exp_iff.mpr hu)
  change payoff (exp u) 1 1 x 0 ≤ J at hf
  simp only [payoff,log_exp,log_one,mul_zero,zero_mul,one_mul,sub_zero,zero_add] at hf
  have he : x*u = J+1 := mul_div_cancel₀ _ hp.ne'
  linarith

variable {Y L : Type} [Fintype Y] [Fintype L] [Nonempty L]


variable {policy : Policy S (Result Y L) A Z} (T : Tape μ policy P Q)

theorem S7_zero (H : Comparison P Q)
    (U V : Y → L → ℝ) (εA εB : ℝ)
    (separate : ∀ rule : RandomizedDecoder Y L,
      ¬ (risk U rule - bayesRisk U ≤ εA ∧ risk V rule - bayesRisk V ≤ εB))
    {β errA errB abst : ℝ} (gap : β < 1)
    (terminate : Tendsto (T.probA (fun _ => true)) atTop (𝓝 1))
    (badA : Tendsto (T.probA (wrong U εA)) atTop (𝓝 errA)) (ea : errA ≤ 0)
    (badB : Tendsto (T.probB (wrong V εB)) atTop (𝓝 errB)) (eb : errB ≤ 0)
    (skip : Tendsto (T.probA Option.isNone) atTop (𝓝 abst)) (hs : abst ≤ β)
    {N : A → ℝ} (counts : ∀ a, Tendsto (T.expected a) atTop (𝓝 (N a))) : False := by
  have hd : ∀ d, accepts U εA d → wrong V εB d := by
    intro d
    cases d with
    | none => simp [accepts]
    | some rule =>
      simp [wrong,accepts]
      intro hu
      by_contra! hv
      exact separate rule ⟨by linarith,by linarith⟩
  have hy (n : ℕ) : T.probB (accepts U εA) n ≤ 0 :=
    (T.mono_B _ _ hd n).trans ((T.limit_B _ badB n).trans eb)
  have h := T.no_false_positive H _ (success_limit T terminate badA skip) hy counts
  linarith

end
end RenewalQEC.Sequential
