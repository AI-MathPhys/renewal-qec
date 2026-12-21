import RenewalQEC.SequentialPolicy

/-! # B.4. A binary test with a strictly positive information requirement -/
namespace RenewalQEC.Sequential
noncomputable section
open Filter Topology Real

variable {A S Z D : Type}

def binaryKL (p q : ℝ) := p*log (p/q) + (1-p)*log ((1-p)/(1-q))

theorem test_ratios {p q : ℝ} (hq : 0 < q) (h : q < p) (hp : p < 1) :
    let r := p/q
    let s := (1-p)/(1-q)
    0 < r ∧ 0 < s ∧ s < r ∧ q*r + (1-q)*s = 1 := by
  have hq' := sub_pos.mpr (h.trans hp)
  have hp' := sub_pos.mpr hp
  have hp0 := hq.trans h
  refine ⟨div_pos hp0 hq,div_pos hp' hq',?_,?_⟩
  · rw [div_lt_div_iff₀ hq' hq]
    linarith
  · field_simp
    ring

theorem binary_strict {p q : ℝ} (hq : 0 < q) (h : q < p) (hp : p < 1) :
    0 < binaryKL p q := by
  have hp0 := hq.trans h
  have hq' := sub_pos.mpr (h.trans hp)
  have hp' := sub_pos.mpr hp
  have hl := log_lt_sub_one_of_pos (div_pos hq hp0) (ne_of_lt ((div_lt_one hp0).mpr h))
  have hr := log_le_sub_one_of_pos (div_pos hq' hp')
  rw [log_div hq.ne' hp0.ne'] at hl
  rw [log_div hq'.ne' hp'.ne'] at hr
  have he := (lt_div_iff₀ hp0).mp ((lt_sub_iff_add_lt).mp hl)
  have hf := (le_div_iff₀ hp').mp ((le_sub_iff_add_le).mp hr)
  rw [binaryKL,log_div hp0.ne' hq.ne',log_div hp'.ne' hq'.ne']
  linarith only [he,hf]

theorem binary_test {p q x y : ℝ} (hq : 0 < q) (h : q < p) (hp : p < 1)
    (hy : y ≤ q) :
    binaryKL p q + (x-p)*(log (p/q)-log ((1-p)/(1-q))) ≤
      payoff (p/q) ((1-p)/(1-q)) 1 x y := by
  obtain ⟨_,_,hs,he⟩ := test_ratios hq h hp
  rw [binaryKL,payoff,log_one]
  linarith only [he,mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hs.le)]

theorem payoff_expectation {r s x y : ℝ} :
    payoff r s 1 x y = (log s+1-s) + x*(log r-log s) - y*(r-s) := by
  rw [payoff,log_one]; ring

namespace Policy
variable (π : Policy S D A Z) (P : Channel A Z)

theorem hit_add (f g k : D → Bool)
    (h : ∀ d, (if f d then (1:ℝ) else 0) + (if g d then 1 else 0) = if k d then 1 else 0)
    (n : ℕ) (st : S) :
    π.hit P f n st + π.hit P g n st = π.hit P k n st := by
  induction n generalizing st with
  | zero =>
    rw [hit,hit,hit]
    cases π st with
    | inl d => exact h d
    | inr _ => exact zero_add _
  | succ n ih =>
    rw [hit,hit,hit]
    cases π st with
    | inl d => exact h d
    | inr t =>
      obtain ⟨a,l⟩ := t
      have hs (b : D → Bool) := mean_hasSum P a (f := fun z => π.hit P b n (l z))
        (fun _ => π.hit_range _ _ _ _)
      exact ((hs f).add (hs g)).unique ((hs k).congr_fun (fun z => by
        simp only [← mul_add,ih]))

theorem hit_mono (f g : D → Bool) (h : ∀ d, f d → g d)
    (n : ℕ) (st : S) : π.hit P f n st ≤ π.hit P g n st := by
  have he := π.hit_add P f (fun d => g d && !f d) g (by
    intro d; specialize h d; cases hf : f d <;> cases hg : g d <;> simp_all) n st
  exact he ▸ le_add_of_nonneg_right (π.hit_range P (fun d => g d && !f d) n st).1

end Policy

end
end RenewalQEC.Sequential
