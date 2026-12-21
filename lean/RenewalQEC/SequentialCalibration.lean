import RenewalQEC.SequentialCost

/-! # Supplement B.4. Theorem S7 for randomized logical-recovery rules -/
namespace RenewalQEC.Sequential
noncomputable section
open Filter Topology Real

variable {A S Z D : Type}

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P Q : Channel A Z} [Fintype A] [DecidableEq A]

variable {Y L : Type} [Fintype Y] [Fintype L] [Nonempty L]

/-- The procedure returns a randomized rule or abstains. -/
abbrev Result (Y L : Type) [Fintype L] := Option (RandomizedDecoder Y L)

def accepts (W : Y → L → ℝ) (tol : ℝ) (d : Result Y L) : Bool :=
  match d with
  | none => false
  | some rule => decide (risk W rule - bayesRisk W ≤ tol)

def wrong (W : Y → L → ℝ) (tol : ℝ) (d : Result Y L) : Bool :=
  d.isSome && !accepts W tol d

variable {policy : Policy S (Result Y L) A Z} (T : Tape μ policy P Q)

omit [IsProbabilityMeasure μ] [Fintype A] in
theorem success_limit {err abst : ℝ} {W : Y → L → ℝ} {tol : ℝ}
    (terminate : Tendsto (T.probA (fun _ => true)) atTop (𝓝 1))
    (bad : Tendsto (T.probA (wrong W tol)) atTop (𝓝 err))
    (skip : Tendsto (T.probA Option.isNone) atTop (𝓝 abst)) :
    Tendsto (T.probA (accepts W tol)) atTop (𝓝 (1-err-abst)) := by
  refine ((terminate.sub bad).sub skip).congr fun n => ?_
  have he := T.split_A (accepts W tol) (wrong W tol) Option.isSome (by
    intro d
    cases d with
    | none => simp [wrong,accepts]
    | some r => simp [wrong]; cases accepts W tol (some r) <;> simp) n
  have ht := T.split_A Option.isSome Option.isNone (fun _ => true)
    (fun d => by cases d <;> simp) n
  linarith

theorem S7 [Nonempty A] (H : Comparison P Q)
    (U V : Y → L → ℝ) (εA εB : ℝ)
    (separate : ∀ rule : RandomizedDecoder Y L,
      ¬ (risk U rule - bayesRisk U ≤ εA ∧ risk V rule - bayesRisk V ≤ εB))
    {α β errA errB abst : ℝ} (ha : 0 < α) (hb : 0 ≤ β) (gap : α < 1-α-β)
    (terminate : Tendsto (T.probA (fun _ => true)) atTop (𝓝 1))
    (badA : Tendsto (T.probA (wrong U εA)) atTop (𝓝 errA)) (ea : errA ≤ α)
    (badB : Tendsto (T.probB (wrong V εB)) atTop (𝓝 errB)) (eb : errB ≤ α)
    (skip : Tendsto (T.probA Option.isNone) atTop (𝓝 abst)) (hs : abst ≤ β)
    {N : A → ℝ} (counts : ∀ a, Tendsto (T.expected a) atTop (𝓝 (N a)))
    (cost : A → ℝ) (hc : ∀ a, 0 < cost a) :
    binaryKL (1-α-β) α ≤ ∑ a, N a * information P Q a ∧
    Tendsto (fun n => ∫ t, policy.spend P cost n (T.seed t) ∂μ) atTop (𝓝 (∑ a, N a * cost a)) ∧
    0 < efficiency P Q cost ∧
    binaryKL (1-α-β) α / efficiency P Q cost ≤ ∑ a, N a * cost a := by
  have hd : ∀ d, accepts U εA d → wrong V εB d := by
    intro d
    cases d with
    | none => simp [accepts]
    | some rule =>
      simp [wrong,accepts]
      intro hu
      by_contra! hv
      exact separate rule ⟨by linarith,by linarith⟩
  have hy (n : ℕ) : T.probB (accepts U εA) n ≤ α :=
    (T.mono_B _ _ hd n).trans ((T.limit_B _ badB n).trans eb)
  have hp : 1-α-β < 1 := by linarith
  have hf := T.information_floor H _ ha gap hp (success_limit T terminate badA skip)
    (by linarith) hy counts
  have hn (a : A) : 0 ≤ N a := ge_of_tendsto' (counts a) (T.expected_nn a)
  exact ⟨hf,T.expected_cost counts cost,cost_conversion hn hc (binary_strict ha gap hp) hf⟩

end
end RenewalQEC.Sequential
