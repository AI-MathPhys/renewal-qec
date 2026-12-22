import RenewalQEC.GCutCount
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # G.5. Explicit square-root cuts and their sublinear log cost -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {m C : ℕ}

def side (m : ℕ) := 2*m+1
def depth (m : ℕ) := Nat.sqrt (side m)
def cap (C m : ℕ) := 3*C*depth m

theorem depth_bounds (m : ℕ) : 0 < depth m ∧ depth m ≤ m+1 ∧
    (depth m : ℝ) ≤ √(side m : ℝ) ∧ side m ≤ 3*depth m^2 := by
  have hl : (depth m)^2 ≤ side m := Nat.sqrt_le' _
  have hu : side m ≤ depth m*depth m+depth m+depth m := Nat.sqrt_le_add _
  have hp : 1 ≤ depth m := Nat.le_sqrt.mpr (by unfold side; omega)
  have hn : depth m ≤ m+1 := by
    by_contra! h
    unfold side at hl
    nlinarith
  exact ⟨hp,hn,(le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hl),by nlinarith⟩

theorem square_cuts {p v w q r : ℝ} {o : Out m} {s : Pair m}
    (hs : kernel p v w q r o s ≠ 0) (h : disagreements (coupled s) ≤ C*side m) :
    ∃ a z, goodCut (coupled s) (depth m) (cap C m) a z ∧
      ((a,z),delta (coupled s) (low a) a,delta (coupled s) z.val z) ∈ choices m (cap C m) := by
  obtain ⟨hp,hn,_,hu⟩ := depth_bounds m
  refine covered hs hn (h.trans_lt ?_)
  unfold cap
  nlinarith [Nat.mul_le_mul_left C hu]

theorem size_cap (m b : ℕ) :
    (choices m b).card ≤ (side m)^2*(14*side m)^(2*b) := by
  have h : (∑ k ∈ range (b+1), (m+1).choose k * 7^k) ≤ (14*side m)^b := by
    calc
      _ ≤ ∑ _k ∈ range (b+1), ((m+1)*7)^b := by
        refine sum_le_sum fun k hk => (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)).trans ?_
        rw [← mul_pow]
        exact Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hk; omega)
      _ = (b+1)*((m+1)*7)^b := by simp
      _ ≤ 2^b*((m+1)*7)^b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by unfold side; omega) _
  refine (choice_count _ _).trans (Nat.mul_le_mul_left _ ?_)
  rw [mul_comm 2 b,pow_mul]
  exact Nat.pow_le_pow_left h _

theorem log_count (m C : ℕ) :
    log ((choices m (cap C m)).card:ℝ) ≤
      (2+6*(C:ℝ))*√(side m : ℝ)*log (14*(side m:ℝ)) := by
  have hd : (1:ℝ) ≤ (side m:ℝ) := by exact_mod_cast (show 1 ≤ side m by unfold side; omega)
  have hp : (0:ℝ) < (side m:ℝ) := by linarith
  have hs := (le_sqrt (by norm_num : (0:ℝ) ≤ 1) hp.le).mpr (by linarith)
  have hl := log_nonneg (show 1 ≤ 14*(side m:ℝ) by linarith)
  by_cases hz : (choices m (cap C m)).card = 0
  · rw [hz,Nat.cast_zero,log_zero]; positivity
  have he : ((choices m (cap C m)).card:ℝ) ≤ (side m:ℝ)^2*(14*(side m:ℝ))^(2*cap C m) :=
    by exact_mod_cast size_cap m (cap C m)
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,cap]
  push_cast
  have h1 := log_le_log hp (show (side m:ℝ) ≤ 14*(side m:ℝ) by linarith)
  have h2 := (depth_bounds m).2.2.1
  nlinarith [mul_le_mul_of_nonneg_right hs hl,
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg C) hl)]

theorem count_limit (C : ℕ) :
    Tendsto (fun m : ℕ => log ((choices m (cap C m)).card:ℝ) / (side m:ℝ)) atTop (𝓝 0) := by
  have hd : Tendsto (fun m => (side m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ side m by unfold side; omega) tendsto_id)
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp hd
  have h2 := (tendsto_const_nhds (x := log 14)).div_atTop (Real.tendsto_sqrt_atTop.comp hd)
  have h := (h2.add h1).const_mul (2+6*(C:ℝ))
  rw [add_zero,mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · intro m
    by_cases hz : (choices m (cap C m)).card = 0
    · simp [hz]
    exact div_nonneg (log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)))
      (by positivity)
  · intro m
    have hp : 0 < (side m:ℝ) := by unfold side; positivity
    have hs := sqrt_pos.mpr hp
    refine (div_le_div_of_nonneg_right (log_count m C) hp.le).trans_eq ?_
    change _ = _ * (log 14 / √(side m:ℝ) + log (side m:ℝ) / (side m:ℝ)^(1/2:ℝ))
    rw [← sqrt_eq_rpow,log_mul (by norm_num) hp.ne',← add_div]
    field_simp
    ring_nf
    simp [sq_sqrt hp.le]

end
end RenewalQEC.Distance.Surface.Square
