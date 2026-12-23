import RenewalQEC.GTestFloor

/-! # G.4. The exact weighted overlap limit for the noisy line -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

theorem bill_lower (hv : Valid v q r) (hw : Valid w q r) {a b c : ℝ}
    (ha : ∀ n : ℕ, 0 < n → (bill v w q r b c n + log (4*q^2))/n ≤ a) :
    rate v w q r b c ≤ a := by
  let R := rate v w q r b c
  let A := log (4*q^2)
  let B := log (4*(1-q)^2)
  have h (k : ℕ) (hk : 0 < k) : (k:ℝ)*R-B+A ≤ (k:ℝ)*a := by
    have hh := (tendsto_const_nhds (x := (k:ℝ)*R-B+A)).add
      (Square.small_loss A ((radius k v w q r)^2))
    rw [add_zero] at hh
    refine le_of_tendsto hh (Eventually.of_forall (fun n => ?_))
    have hp : 0 < Square.side n := by unfold Square.side; omega
    have ht := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hk hp) :
      0 < (↑(k*Square.side n:ℕ):ℝ))).mp (ha _ (Nat.mul_pos hk hp))
    rw [Nat.cast_mul] at ht
    change (k:ℝ)*R-B+A + (A-√((Square.side n:ℝ)*(radius k v w q r)^2))/(Square.side n:ℝ) ≤ _
    rw [← le_sub_iff_add_le',div_le_iff₀ (Nat.cast_pos.mpr hp)]
    unfold A B R
    linarith only [bill_floor hv hw b c k (Square.side n) hk,ht]
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := (tendsto_const_nhds (x := R)).add ((tendsto_const_nhds (x := A-B)).div_atTop hd)
  rw [add_zero] at he
  refine le_of_tendsto he ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  change R+(A-B)/(k:ℝ) ≤ a
  rw [← le_sub_iff_add_le',div_le_iff₀ (Nat.cast_pos.mpr hk)]
  linarith [h k hk]

theorem line_overlap (hv : Valid v q r) (hw : Valid w q r) (b c : ℝ) :
    Tendsto (fun n : ℕ => log (test n v w q r (n*b) (n*c))/(n:ℝ)) atTop
      (𝓝 (rate v w q r b c)) := by
  obtain ⟨a,ha,h⟩ := bill_limit hv hw b c
  rw [le_antisymm (bill_lower hv hw h) (bill_upper hv hw ha)]
  exact ha

theorem test_power (hv : Valid v q r) (hw : Valid w q r) (b c : ℝ) :
    Tendsto (fun n : ℕ => test n v w q r (n*b) (n*c) ^ (n:ℝ)⁻¹) atTop
      (𝓝 (exp (rate v w q r b c))) := by
  refine ((continuous_exp.tendsto _).comp (line_overlap hv hw b c)).congr (fun n => ?_)
  rw [rpow_def_of_pos (test_pos hv hw _ _ _),← div_eq_mul_inv]
  rfl

end
end RenewalQEC.Distance.Surface.Line
