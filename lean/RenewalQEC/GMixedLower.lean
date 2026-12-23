import RenewalQEC.GMixedLoss

/-! # G.5. From a strict two-profile target to an eventual physical lower bound -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {p v w q r s b d z c : ℝ} {M k l : ℕ} {T U : Block p v w q r}

def rounding (T U : Block p v w q r) (t : ℝ) :=
  2*(height T.cut:ℝ)*T.g t + 2*(height U.cut:ℝ)*U.g t

theorem realized_lower (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hn : Counts (height T.cut) (height U.cut) M s k l)
    (P : Placement (jointMenu T U k l) M (joinBudget T U) c)
    (a : ℝ) (ha : ∀ t ∈ rangeT, a ≤ rounding T U t)
    (hz : ∀ t ∈ rangeT, z ≤ normalized (blended T U s) b d t) :
    z+(log (c^joinBudget T U)+a-√((side M:ℝ)*lossRate T U))/(side M:ℝ) ≤
      log (weighted M p v w q r ((side M:ℝ)*b) ((side M:ℝ)*d))/(side M:ℝ) := by
  have hu := P.menu_bound h hw ⟨hc.1.le,hc.2⟩
    (l := fun i => -radius (jointMenu T U k l i))
    (u := fun i => radius (jointMenu T U k l i))
    (fun i x _ => radius_bound _ x) (range_total hn) ((side M:ℝ)*b) ((side M:ℝ)*d)
  have hp : 0 < (side M:ℝ) := by unfold side; positivity
  have he := log_le_log (mul_pos (pow_pos hc.1 _) (exp_pos _)) hu
  obtain ⟨t,ht,hm⟩ := minimum_exists (menuObj_cont (jointMenu T U k l)
    ((side M:ℝ)*b) ((side M:ℝ)*d))
  rw [log_mul (pow_pos hc.1 _).ne' (exp_pos _).ne',log_exp,least_eq ht hm] at he
  rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  have hf := ha t ht
  unfold rounding at hf
  linarith only [he,hf,round_floor h hw hn ht b d,mul_le_mul_of_nonneg_left (hz t ht) hp.le]

theorem blend_cont (T U : Block p v w q r) (s : ℝ) : Continuous (blended T U s) :=
  (continuous_const.mul T.cont).add (continuous_const.mul U.cont)

theorem mixed_lower (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ rangeT)
    {B C : ℕ → ℝ} (hb : Tendsto (fun m => B m/(side m:ℝ)) atTop (𝓝 b))
    (hd : Tendsto (fun m => C m/(side m:ℝ)) atTop (𝓝 d))
    (hz : ∀ t ∈ rangeT, z < normalized (blended T U s) b d t) :
    ∀ᶠ m in atTop, z < log (weighted m p v w q r (B m) (C m))/(side m:ℝ) := by
  obtain ⟨c,hc,hl,hr⟩ := affordable_both h hw hq
  obtain ⟨t,ht,hm⟩ := minimum_exists (normalized_cont (blend_cont T U s).continuousOn b d)
  have ha : Continuous (rounding T U) :=
    (continuous_const.mul T.cont).add (continuous_const.mul U.cont)
  obtain ⟨u,_,hu⟩ := minimum_exists ha.continuousOn
  let f (m : ℕ) := normalized (blended T U s) (B m/(side m:ℝ)) (C m/(side m:ℝ))
  have hf : TendstoUniformlyOn f (normalized (blended T U s) b d) atTop rangeT :=
    weight_uniform (F := fun _ => blended T U s) (Metric.tendstoUniformlyOn_iff.mpr
      (fun _ he => Eventually.of_forall fun _ _ _ => by simpa using he)) hb hd
  choose y hy ho using fun m => minimum_exists
    (show ContinuousOn (f m) rangeT from normalized_cont (blend_cont T U s).continuousOn _ _)
  have he := (min_limit hf ht hm hy ho).add
    (small_loss (log (c^joinBudget T U)+rounding T U u) (lossRate T U))
  rw [add_zero] at he
  filter_upwards [mixed_placement T U hs hl hr,he.eventually_const_lt (hz t ht)] with m H h'
  obtain ⟨k,l,hn,⟨P⟩⟩ := H
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  have hx := realized_lower (b := B m/(side m:ℝ)) (d := C m/(side m:ℝ)) (z := f m (y m))
    h hw hc hn P (rounding T U u) (fun _ h => hu h) (fun _ h => ho m h)
  rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'] at hx
  exact h'.trans_le hx

end
end RenewalQEC.Distance.Surface.Square
