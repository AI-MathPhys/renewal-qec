import RenewalQEC.GJoinRuns
import RenewalQEC.GSelectMenu

/-! # G.5. Sublinear finite loss and a constant rounding error for two fixed types -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {p v w q r c s b d t : ℝ} {M k l : ℕ}

def radius (T : Block p v w q r) := ∑ x, |Match.score T.A T.B x|

theorem radius_bound (T : Block p v w q r) (x : T.Input) :
    Match.score T.A T.B x ∈ Set.Icc (-radius T) (radius T) :=
  abs_le.mp (single_le_sum (fun i _ => abs_nonneg (Match.score T.A T.B i)) (mem_univ x))

def lossRate (T U : Block p v w q r) := (radius T)^2+(radius U)^2

theorem range_total {T U : Block p v w q r}
    (h : Counts (height T.cut) (height U.cut) M s k l) :
    (∑ i, (radius (jointMenu T U k l i) - -radius (jointMenu T U k l i))^2/4) ≤
      (side M:ℝ)*lossRate T U := by
  rw [Fintype.sum_sum_type]
  simp only [jointMenu,twoTypes,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have he := h.space
  have hk : ((2*k:ℕ):ℝ) ≤ (side M:ℝ) := by
    have hh := Nat.le_mul_of_pos_right k (Nat.cast_pos.mp T.size)
    exact_mod_cast (show 2*k ≤ side M by unfold side; omega)
  have hl : ((2*l:ℕ):ℝ) ≤ (side M:ℝ) := by
    have hh := Nat.le_mul_of_pos_right l (Nat.cast_pos.mp U.size)
    exact_mod_cast (show 2*l ≤ side M by unfold side; omega)
  unfold lossRate
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (radius T)),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (radius U))]

def blended (T U : Block p v w q r) (s t : ℝ) := s*T.g t+(1-s)*U.g t

theorem copy_log (T : Block p v w q r) (k : ℕ) (t : ℝ) :
    ((2*k:ℕ):ℝ)*log (blockH p v w q r t T.cut) = (((2*k)*height T.cut:ℕ):ℝ)*T.g t := by
  rw [Nat.cast_mul (2*k),Block.g,mul_assoc,mul_div_cancel₀ _ T.size.ne']

theorem round_floor {T U : Block p v w q r}
    (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hc : Counts (height T.cut) (height U.cut) M s k l) (ht : t ∈ rangeT) (b d : ℝ) :
    (side M:ℝ)*normalized (blended T U s) b d t+
        2*(height T.cut:ℝ)*T.g t+2*(height U.cut:ℝ)*U.g t ≤
      menuObj (jointMenu T U k l) ((side M:ℝ)*b) ((side M:ℝ)*d) t := by
  simp only [menuObj,normalized,blended]
  rw [Fintype.sum_sum_type]
  simp only [jointMenu,twoTypes,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,copy_log]
  linarith only [mul_le_mul_of_nonpos_right hc.left (T.sign h hw ht),
    mul_le_mul_of_nonpos_right hc.right (U.sign h hw ht)]

theorem small_loss (a b : ℝ) :
    Tendsto (fun M => (a-√((side M:ℝ)*b))/(side M:ℝ)) atTop (𝓝 0) := by
  have hd : Tendsto (fun m => (side m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ side m by unfold side; omega) tendsto_id)
  have h1 := (tendsto_const_nhds (x := a)).div_atTop hd
  have h2 := (tendsto_const_nhds (x := √b)).div_atTop (Real.tendsto_sqrt_atTop.comp hd)
  have hh := h1.sub h2
  rw [sub_zero] at hh
  refine hh.congr (fun M => ?_)
  have hp : 0 < (side M:ℝ) := by unfold side; positivity
  change a/(side M:ℝ)-√b/√(side M:ℝ) = _
  rw [sub_div,sqrt_mul hp.le]
  congr 1
  rw [div_eq_div_iff (sqrt_pos.mpr hp).ne' hp.ne',mul_right_comm,mul_self_sqrt hp.le,mul_comm]

end
end RenewalQEC.Distance.Surface.Square
