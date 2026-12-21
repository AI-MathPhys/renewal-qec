import RenewalQEC.SequentialSideBox

/-! # Supplement B.3. Check the two noisy margin signs in the kernel -/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NoisyBox

def mass (b up odd : Bool) :=
  ∑ z : Word, if wordParity z = odd then termNat b up z else 0

def margin := rep3NoisyMargin (T := 3) (fun _ _ => false)

set_option maxHeartbeats 1400000 in
theorem verify :
    mass false true false < mass false false true ∧
    mass true true true < mass true false false := by decide +kernel

theorem mass_quotient (b up odd : Bool) :
    (mass b up odd : ℝ) / totalDen =
    ∑ z : Word, if wordParity z = odd then (termNat b up z : ℝ)/totalDen else 0 := by
  unfold mass
  rw [Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp

theorem margin_sum (θ : CertParam 3) :
    margin θ = ∑ z : Word, if wordParity z then -term θ z else term θ z := by
  rw [margin, rep3NoisyMargin_allZero_factored]
  apply Finset.sum_congr rfl
  intro z _
  change (if wordParity z then (-1:ℝ) else 1) * wordProb θ.p θ.ret z *
    side θ θ.qL z * side θ θ.qR z = _
  cases wordParity z <;> simp [term]

theorem signs {θ : CertParam 3} {b : Bool} (h : Box θ b) :
    if b then 0 < margin θ else margin θ < 0 := by
  have hd : 0 < totalDen := by norm_num [totalDen,den]
  rw [margin_sum]
  cases b
  · have hu : (mass false true false : ℝ)/totalDen - (mass false false true : ℝ)/totalDen < 0 :=
      sub_neg.mpr ((div_lt_div_iff_of_pos_right hd).mpr (Nat.cast_lt.mpr verify.1))
    rw [mass_quotient,mass_quotient,← Finset.sum_sub_distrib] at hu
    apply lt_of_le_of_lt _ hu
    apply Finset.sum_le_sum
    intro z _
    cases wordParity z
    · simpa using (term_box h z).2
    · simpa using (term_box h z).1
  · have hl : 0 < (mass true false false : ℝ)/totalDen - (mass true true true : ℝ)/totalDen :=
      sub_pos.mpr ((div_lt_div_iff_of_pos_right hd).mpr (Nat.cast_lt.mpr verify.2))
    rw [mass_quotient,mass_quotient,← Finset.sum_sub_distrib] at hl
    apply lt_of_lt_of_le hl
    apply Finset.sum_le_sum
    intro z _
    cases wordParity z
    · simpa using (term_box h z).1
    · simpa using (term_box h z).2

end NoisyBox

end
end RenewalQEC.Sequential
