import RenewalQEC.SequentialInformation

/-! # B.4. Adaptive experiments stopped after at most n observations

A state can contain the entire past and a private random tape. A policy
either stops with an output or selects an action and a continuation for
each observation. The same policy is used for both observation laws.
-/
namespace RenewalQEC.Sequential
noncomputable section
open Filter Topology Real

variable {A S Z D : Type}

abbrev Policy (S D A Z : Type) := S → D ⊕ (A × (Z → S))

namespace Policy
variable (π : Policy S D A Z) (P : Channel A Z)

/-- Probability of having stopped with an output in the event by time n. -/
def hit (event : D → Bool) : ℕ → S → ℝ
  | 0, st => match π st with
    | .inl d => if event d then 1 else 0
    | .inr _ => 0
  | n+1, st => match π st with
    | .inl d => if event d then 1 else 0
    | .inr (a,k) => mean P a (fun z => hit event n (k z))

def spend (w : A → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n+1, st => match π st with
    | .inl _ => 0
    | .inr (a,k) => w a + mean P a (fun z => spend w n (k z))

theorem hit_range (event : D → Bool) (n : ℕ) (st : S) :
    0 ≤ π.hit P event n st ∧ π.hit P event n st ≤ 1 := by
  induction n generalizing st with
  | zero =>
    rw [hit]; split
    · split <;> norm_num
    · norm_num
  | succ n ih =>
    rw [hit]; split
    · split <;> norm_num
    · exact mean_range _ _ (fun _ => ih _)

theorem spend_range {w : A → ℝ} {b : ℝ} (hb : 0 ≤ b) (hw : ∀ a, 0 ≤ w a ∧ w a ≤ b)
    (n : ℕ) (st : S) : 0 ≤ π.spend P w n st ∧ π.spend P w n st ≤ n*b := by
  induction n generalizing st with
  | zero => simp [spend]
  | succ n ih =>
    rw [spend]; split
    · exact ⟨le_rfl,by positivity⟩
    · rename_i a k _
      obtain ⟨h1,h2⟩ := mean_range P a (f := fun z => π.spend P w n (k z)) fun _ => ih _
      push_cast
      exact ⟨add_nonneg (hw a).1 h1,by linarith [(hw a).2]⟩

variable [Fintype A] [DecidableEq A]

def visits (a : A) := π.spend P (fun i => if i = a then 1 else 0)

omit [Fintype A] in
theorem visits_range (a : A) (n : ℕ) (st : S) :
    0 ≤ π.visits P a n st ∧ π.visits P a n st ≤ n := by
  simpa [visits] using π.spend_range P (w := fun i => if i = a then 1 else 0) zero_le_one
    (fun i => by dsimp only; split <;> norm_num) n st

theorem weighted_count (w : A → ℝ) (n : ℕ) (st : S) :
    π.spend P w n st = ∑ i, π.visits P i n st * w i := by
  induction n generalizing st with
  | zero => simp [visits,spend]
  | succ n ih =>
    cases h : π st with
    | inl d => simp [visits,spend,h]
    | inr t =>
      obtain ⟨a,k⟩ := t
      have he : mean P a (fun z => π.spend P w n (k z)) =
          ∑ i, mean P a (fun z => π.visits P i n (k z)) * w i := by
        have hs := hasSum_sum (s := Finset.univ) (fun i _ =>
          (mean_hasSum P a (f := fun z => π.visits P i n (k z))
            (fun z => π.visits_range P i n (k z))).mul_right (w i))
        rw [← hs.tsum_eq]
        unfold mean
        refine tsum_congr fun z => ?_
        dsimp only
        rw [ih,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [spend,h]
      simp only [visits,spend,h,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,one_mul]
      simpa [visits] using congrArg (fun x => w a + x) he

end Policy

namespace Policy
variable (π : Policy S D A Z) {P Q : Channel A Z}

theorem adaptive_test [Fintype A] (H : Comparison P Q) (event : D → Bool)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (n : ℕ) (st : S) (u : ℝ) (hu : 0 < u) :
    payoff r s u (π.hit P event n st) (π.hit Q event n st) ≤ π.spend P (information P Q) n st := by
  have hb (v : ℝ) (hv : 0 < v) : ∀ x : Bool, payoff r s v (if x then 1 else 0) (if x then 1 else 0) ≤ 0 := by
    intro x; cases x
    · simpa [payoff] using constant_test hs hv
    · simpa [payoff] using constant_test hr hv
  induction n generalizing st u with
  | zero =>
    rw [hit,hit,spend]
    cases π st with
    | inl d => exact hb u hu (event d)
    | inr _ => exact hb u hu false
  | succ n ih =>
    rw [hit,hit,spend]
    cases π st with
    | inl d => exact hb u hu (event d)
    | inr t =>
      obtain ⟨a,k⟩ := t
      let b := ∑ i, information P Q i
      have hw (i) : 0 ≤ information P Q i ∧ information P Q i ≤ b :=
        ⟨info_nonnegative H i,Finset.single_le_sum (fun j _ => info_nonnegative H j)
          (Finset.mem_univ i)⟩
      refine one_step H a hr hs hu (x := fun z => π.hit P event n (k z))
        (y := fun z => π.hit Q event n (k z))
        (c := fun z => π.spend P (information P Q) n (k z))
        (fun _ => π.hit_range _ _ _ _) (fun _ => π.hit_range _ _ _ _)
        (fun _ => π.spend_range P ((hw a).1.trans (hw a).2) hw _ _) ?_
      intro z v hv
      exact ih (k z) v hv

end Policy

end
end RenewalQEC.Sequential
