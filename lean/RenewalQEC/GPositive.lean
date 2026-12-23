import RenewalQEC.GNegative

/-! # G.5. The positive regime and vanishing differences of normalized logarithms -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Filter Topology
variable {X Y : ℕ → ℝ} {a : ℝ}

theorem side_large : Tendsto (fun m => (side m:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (fun m => show m ≤ side m by unfold side; omega) tendsto_id)

theorem sublinear_ratio (hx : ∀ m, 0 < X m) (hy : ∀ m, 0 < Y m)
    (hu : Tendsto (fun m => log (X m)/(side m:ℝ)) atTop (𝓝 a))
    (hv : Tendsto (fun m => log (Y m)/(side m:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun m => log (X m/Y m)/(side m:ℝ)) atTop (𝓝 0) := by
  have h := hu.sub hv
  rw [sub_self] at h
  exact h.congr (fun m => by rw [log_div (hx m).ne' (hy m).ne',sub_div])

theorem growing (hp : ∀ m, 0 ≤ X m) (ha : 0 < a)
    (h : Tendsto (fun m => log (1+X m)/(side m:ℝ)) atTop (𝓝 a)) :
    (∀ᶠ m in atTop, 1 < X m) ∧
    Tendsto (fun m => log (X m)/(side m:ℝ)) atTop (𝓝 a) ∧
    Tendsto (fun m => X m ^ (side m:ℝ)⁻¹) atTop (𝓝 (exp a)) := by
  have ht := (tendsto_const_nhds (x := log 2)).div_atTop side_large
  have he : ∀ᶠ m in atTop, 1 < X m := by
    filter_upwards [ht.eventually_lt h ha] with m hm
    have hd : 0 < (side m:ℝ) := by unfold side; positivity
    have hl := (div_lt_div_iff_of_pos_right hd).mp hm
    have hl' := (log_lt_log_iff (by norm_num : (0:ℝ) < 2)
      (show 0 < 1+X m by linarith [hp m])).mp hl
    linarith
  have hh := h.sub ht
  rw [sub_zero] at hh
  have hu : Tendsto (fun m => log (X m)/(side m:ℝ)) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh h ?_ ?_ <;>
      filter_upwards [he] with m hm
    · change log (1+X m)/_-log 2/_ ≤ _
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [sub_le_iff_le_add,← log_mul (by linarith) (by norm_num)]
      exact log_le_log (by linarith) (by linarith)
    exact div_le_div_of_nonneg_right (log_le_log (by linarith) (by linarith)) (Nat.cast_nonneg _)
  refine ⟨he,hu,((continuous_exp.tendsto _).comp hu).congr' ?_⟩
  filter_upwards [he] with m hm
  rw [rpow_def_of_pos (by linarith : 0 < X m),← div_eq_mul_inv]
  rfl

end
end RenewalQEC.Distance.Surface.Square
