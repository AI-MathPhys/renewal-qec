import RenewalQEC.GFactorWalk

/-! # G.4–G.5. The exact physical rate from independently rounded tables -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor
noncomputable section
open Real Finset
open scoped Classical
variable {I J K H : Type} {v w q r t a : ℝ}

variable {P : Table I J} {Q : Table K H} {e : I → Bool} {f : K → Bool}
variable [Fintype J] [Fintype H]

variable (hp : Covers P e v r) (hq : Covers Q f w r)
include hp hq

theorem lower_rate (hv : Valid v q r) (hw : Valid w q r)
    (h1 : Minor P v q r) (h2 : Minor Q w q r) (ha : 0 ≤ a)
    {z : I × K → ℝ} (hz : ∀ i ∈ pairs e f, z i ≤ 1)
    (hpz : ∃ i ∈ pairs e f, 0 < z i)
    (he : ∀ i ∈ pairs e f, a*z i ≤ applyPair P Q z i) :
    a ≤ L v w q r (1/2) := by
  rcases ha.eq_or_lt with h|h
  · exact h.ge.trans (exp_pos _).le
  obtain ⟨i,hi,hz'⟩ := hpz
  have hh : f i.2 = !(e i.1) := hi
  have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
  obtain ⟨C,_,hC⟩ := below_input hv hw ht
  refine Mesh.power_compare (c := C/z i) h (exp_pos _).le fun n => ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hz']
  have hy := hq.dom i.2
  rw [hh] at hy
  exact (finite_lower hp hq hv hw h1 h2 ha hz he n i hi).trans
    (hC n _ _ _ (P.nn _) (Q.nn _) (hp.dom _) hy)

theorem upper_rate (hv : Valid v q r) (hw : Valid w q r)
    (h1 : Major P v q r) (h2 : Major Q w q r) (ha : 0 ≤ a)
    {z : I × K → ℝ} (hz : ∀ i ∈ pairs e f, 4 ≤ z i)
    (he : ∀ i ∈ pairs e f, applyPair P Q z i ≤ a*z i) :
    L v w q r (1/2) ≤ a := by
  have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
  have hl : 0 < L v w q r (1/2) := exp_pos _
  have hs (b : Bool) : ∃ i ∈ pairs e f,
      P.x i.1 = unitRow v r b ∧ Q.x i.2 = unitRow w r (!b) := includes hp hq b
  choose i hi hx hy using hs
  refine Mesh.power_compare (c := (4*(1-q)^2*(∑ b, z (i b)))/L v w q r (1/2))
    hl ha fun n => ?_
  have hh (b : Bool) : value n v w q r (1/2) (unitRow v r b) (unitRow w r (!b)) ≤
      a^n*z (i b) := by
    rw [← hx,← hy]
    exact finite_upper hp hq hv hw h1 h2 ha hz he n _ (hi b)
  have hu := (above_input hv hw ht n).trans (sum_le_sum (s := univ) (fun b _ => hh b))
  rw [← mul_sum] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀' hl]
  refine (horizon hv hw ht n).2.trans ?_
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*(1-q)^2)).trans_eq (by ring)

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor
