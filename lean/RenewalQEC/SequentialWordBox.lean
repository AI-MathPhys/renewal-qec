import RenewalQEC.SequentialBox

/-! # B.3. Outward bounds on all eight three-round renewal probabilities

Use integers in units of 1/100000. The first Boolean index selects the
source, and the second selects the upper rather than the lower endpoint.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NoisyBox

abbrev Word := Fin 3 → Bool
abbrev Errors := Fin 2 → Bool

def weight (b up : Bool) (z : Word) : ℕ :=
  match z 0, z 1, z 2 with
  | false, false, false =>
    if b then (if up then 32467 else 28322) else (if up then 25066 else 20858)
  | true, false, true =>
    if b then (if up then 30595 else 28678) else (if up then 23064 else 21343)
  | true, false, false | false, false, true =>
    if b then (if up then 4438 else 2213) else (if up then 11902 else 9614)
  | false, true, false => if up then 33620 else 31537
  | true, true, false | false, true, true => if up then 774 else 0
  | true, true, true => if up then 18 else 0

set_option maxHeartbeats 1100000 in
theorem word_box {θ : CertParam 3} {b : Bool} (h : Box θ b) (z : Word) :
    wordProb θ.p θ.ret z ∈ Set.Icc ((weight b false z : ℝ) / 100000)
      ((weight b true z : ℝ) / 100000) := by
  let p := θ.p
  let f := θ.ret 1
  let g := θ.ret 2 - θ.ret 1 ^ 2
  have hp : p ∈ Set.Icc (0.3304:ℝ) 0.3362 := h.rate
  have hf : f ∈ Set.Icc (0:ℝ) 0.023 := h.first
  have hg : g ∈ Set.Icc (fLo b) (fHi b) := h.second
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp.1
  have hf0 := hf.1
  have hf1 : 0 ≤ 1-f := by linarith [hf.2]
  have hg0 : 0 ≤ g := le_trans (by cases b <;> norm_num [fLo]) hg.1
  have prod (y l u : ℝ) (hl : 0 ≤ l) (hy : l ≤ y) (hu : y ≤ u) :
      0.3304*l ≤ p*y ∧ p*y ≤ 0.3362*u :=
    ⟨mul_le_mul hp.1 hy hl hp0,mul_le_mul hp.2 hu (hl.trans hy) (by norm_num)⟩
  have hw := prod (3-2*f-g) (3-2*0.023-fHi b) (3-fLo b)
    (by cases b <;> norm_num [fHi]) (by linarith [hf.2,hg.2]) (by linarith [hg.1])
  have hs := prod (1-f-g) (1-0.023-fHi b) (1-fLo b)
    (by cases b <;> norm_num [fHi]) (by linarith [hf.2,hg.2]) (by linarith [hg.1])
  have hd := prod g (fLo b) (fHi b) (by cases b <;> norm_num [fLo]) hg.1 hg.2
  have hi := prod ((1-f)^2) ((1-0.023)^2) 1 (by norm_num)
    (by nlinarith [hf.2]) (by nlinarith [mul_nonneg hf0 hf1])
  have ht := prod (f*(1-f)) 0 0.023 (by norm_num)
    (mul_nonneg hf0 hf1) (by nlinarith [hf.2])
  have he := prod (f^2) 0 (0.023^2) le_rfl (sq_nonneg _) (pow_le_pow_left₀ hf0 hf.2 2)
  rw [wordProb_three]
  dsimp only [p,g,f] at hw hs hd hi ht he
  unfold weight
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases b <;>
    norm_num [Set.mem_Icc, fLo, fHi] at hw hs hd ⊢ <;>
    constructor <;> linarith only [hw,hs,hd,hi,ht,he]

end NoisyBox

end
end RenewalQEC.Sequential
