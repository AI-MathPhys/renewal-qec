import RenewalQEC.GStripChecks
import RenewalQEC.GStripLaw

/-! # G.5. Terminal plaquette marginal and strict separation of recurrences -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

def mean (p r v : ℝ) := (1-(1-2*terminalRate p v r)^4)/2

theorem terminal_sign (p v r : ℝ) :
    ∑ z, measured p v r z * paritySign z.2 = 1-2*terminalRate p v r := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [← sum_mul,terminal_law]
  simp [bern,paritySign]
  ring

theorem face_mean (p v r : ℝ) (b : Bool) :
    (∑ a : Face → Site 2, if parity a = b then ∏ c, measured p v r (a c) else 0) =
      bern (mean p r v) b := by
  let P (a : Face → Site 2) := ∏ c, measured p v r (a c)
  have hu : ∑ a, P a = 1 := by
    unfold P
    rw [← Fintype.prod_sum (fun _ : Face => measured p v r)]
    simp [measured_one]
  have hs : ∑ a, P a * paritySign (parity a) = (1-2*terminalRate p v r)^4 := by
    have hd (a : Face → Site 2) : paritySign (parity a) = ∏ c, paritySign (a c).2 :=
      decode (Methods.Patch.norm (fun c => (a c).2))
    simp only [P,hd,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun _ : Face => fun z => measured p v r z * paritySign z.2)]
    simp [terminal_sign,Face]
  have he (a : Face → Site 2) :
      (if parity a = b then P a else 0) = (P a + P a*paritySign (parity a)*paritySign b)/2 := by
    cases b <;> cases parity a <;> norm_num [paritySign]
  change (∑ a, if parity a = b then P a else 0) = _
  simp only [he,← sum_div,sum_add_distrib,← sum_mul,hu,hs]
  cases b <;> simp [bern,paritySign,mean] <;> ring

theorem bias_bounds (h : Good p v q r) :
    1-2*terminalRate p v r ∈ Set.Ioc (0:ℝ) 1 := by
  have ha : 0 ≤ p*(3-2*v) :=
    mul_nonneg h.bulk.1.le (by linarith [h.recur.2])
  have hb : p*(3-2*v) < 1/2 := by nlinarith [h.bulk.1,h.bulk.2,h.recur.1]
  have hc : 0 < 1-2*r := by linarith [h.late.2]
  unfold terminalRate
  exact ⟨by nlinarith [mul_pos hc (sub_pos.mpr hb)],by nlinarith [h.late.1,mul_nonneg hc.le ha]⟩

theorem mean_prob (h : Good p v q r) : mean p r v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := bias_bounds h
  unfold mean
  exact ⟨by linarith [pow_le_one₀ ha.le hb (n := 4)],by linarith [pow_nonneg ha.le 4]⟩

theorem separated (ha : Good p v q r) (hb : Good p w q r)
    (h : mean p r v = mean p r w) : v = w := by
  have he : (1-2*terminalRate p v r)^4 = (1-2*terminalRate p w r)^4 := by
    unfold mean at h; linarith
  have hh := pow_left_inj₀ (bias_bounds ha).1.le (bias_bounds hb).1.le (by decide : 4 ≠ 0) |>.mp he
  unfold terminalRate at hh
  have hn : (1-2*r)*p ≠ 0 := (mul_pos (by linarith [ha.late.2]) ha.bulk.1).ne'
  apply mul_left_cancel₀ hn
  linarith

end
end RenewalQEC.Distance.Surface.Square.Strip
