import RenewalQEC.GScoreChange

/-! # G.2. Perturbation of the normalized tilted distribution in the L¹ norm -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}


theorem prob_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : a ≤ 1) (hv : b ≤ 1) :
    |a-b| ≤ |log a-log b| := by
  have aux {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hh : s ≤ 1) :
      s-t ≤ |log s-log t| := by
    have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos ht hs)) hs.le
    rw [log_div ht.ne' hs.ne',sub_mul (t/s),div_mul_cancel₀ _ hs.ne',one_mul] at h
    have g := mul_le_of_le_one_right (abs_nonneg (log s-log t)) hh
    linarith only [h,g,mul_le_mul_of_nonneg_right (le_abs_self (log s-log t)) hs.le]
  exact abs_sub_le_iff.mpr ⟨aux ha hb hu,by rw [abs_sub_comm (log a)];exact aux hb ha hv⟩

theorem scale_log (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) :
    |log (P.tiltSum Q)-log P.aff| ≤ Box.scaleCost p e*|x| := by
  have hh := h.gap_both k hn.1 hn.2.1 hn.2.2.1
  have hl : P.aff ≤ P.tiltSum Q := by
    rw [← sub_nonneg,P.single_gap]
    exact add_nonneg (gap_nn P.posA.le P.hb.le Q.posA Q.hb)
      (gap_nn P.hc.le P.hb.le Q.hc Q.hb)
  have hu := h.pow_bound hh 1
  rw [pow_one,pow_one,Nat.cast_one,mul_one] at hu
  have he := log_le_log (P.tilt_pos Q) hu
  rw [log_mul (exp_pos _).ne' P.aff_pos.ne',log_exp] at he
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log P.aff_pos hl))]
  have hc : 0 ≤ Box.scaleCost p e := by
    have := h.eps; unfold Box.scaleCost Box.quadCost; positivity
  linarith only [he,mul_le_mul_of_nonneg_left
    (show x^2 ≤ |x| by nlinarith [sq_abs x,hn.2.2.2,abs_nonneg x]) hc]

def factor (p e : ℝ) := p/e + Box.scaleCost p e

theorem nu_one (P Q : Law K m p) (t : Bool) : ∑ i, P.nu Q t i = 1 := by
  simp only [Law.nu,← sum_div,P.tilted_sum Q,div_self (P.tilt_pos Q).ne']

theorem nu_change (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t : Bool) (i : Boundary) :
    |P.nu Q t i-P.sym t i| ≤ factor p e*|x| := by
  have hh (j) : 0 < P.nu Q t j := div_pos (P.tilted_pos Q t j) (P.tilt_pos Q)
  have hs := P.sym_pos t
  refine (prob_log (hh i) (hs i)
    ((single_le_sum (fun j _ => (hh j).le) (mem_univ i)).trans_eq (nu_one P Q t))
    ((single_le_sum (fun j _ => (hs j).le) (mem_univ i)).trans_eq (P.sym_norm t))).trans ?_
  have he := log_tilt P P t i
  rw [self_weight,log_mul (hs i).ne' P.aff_pos.ne'] at he
  rw [Law.nu,log_div (P.tilted_pos Q t i).ne' (P.tilt_pos Q).ne',log_tilt,factor,abs_le]
  obtain ⟨h1,h2⟩ := abs_le.mp (log_score h k hn t i)
  obtain ⟨h3,h4⟩ := abs_le.mp (scale_log h k hn)
  constructor <;> linarith only [he,h1,h2,h3,h4]

theorem l1_change (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t : Bool) :
    ∑ i, |P.nu Q t i-P.sym t i| ≤ 4*factor p e*|x| :=
  (sum_le_sum fun i _ => nu_change h k hn t i).trans_eq (by simp [Boundary]; ring)

end
end RenewalQEC.Distance.SuppG.Margin
