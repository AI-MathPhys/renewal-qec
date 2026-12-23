import RenewalQEC.GPlacement

/-! # G.5. Repetition with fixed cost gives the moment limit

A lower bound on the filled height is unnecessary because the log moment
of a block is nonpositive. The bounded pin count is essential. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {p v w q r c t : ℝ} {M N k : ℕ}

def Repeatable (T : Block p v w q r) : Prop :=
  ∃ c ∈ Set.Ioc (0:ℝ) 1, ∃ N : ℕ, ∀ᶠ M : ℕ in atTop,
    ∃ k : ℕ, k * height T.cut ≤ side M ∧
      Nonempty (Placement (fun _ : Fin k => T) M N c)

theorem repetition_bound (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (T : Block p v w q r) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hk : k * height T.cut ≤ side M) (D : Placement (fun _ : Fin k => T) M N c) :
    T.g t + log (c^N)/(side M:ℝ) ≤ normLog M p v w r t q := by
  have ha := D.lower h hw ⟨hc.1.le,hc.2⟩ ht
  simp only [prod_const,card_univ,Fintype.card_fin] at ha
  have hp := block_pos T.active t
  have hc' := pow_pos hc.1 N
  have he := log_le_log (mul_pos hc' (pow_pos hp k)) ha
  rw [log_mul hc'.ne' (pow_pos hp k).ne',log_pow (blockH p v w q r t T.cut) k] at he
  have hk' : (k:ℝ) * (height T.cut:ℝ) ≤ (side M:ℝ) := by exact_mod_cast hk
  have hs := mul_le_mul_of_nonpos_right hk' (T.sign h hw ht)
  rw [mul_assoc,show (height T.cut:ℝ)*T.g t = log (blockH p v w q r t T.cut)
    from mul_div_cancel₀ _ T.size.ne'] at hs
  have hd : 0 < (side M:ℝ) := by unfold side; positivity
  rw [normLog,le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
  linarith

theorem Repeatable.lower {T : Block p v w q r} (he : Repeatable T)
    (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (b : ℝ) (hb : b < T.g t) :
    ∀ᶠ M : ℕ in atTop, b < normLog M p v w r t q := by
  obtain ⟨c,hc,N,hn⟩ := he
  have hd : Tendsto (fun m => (side m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ side m by unfold side; omega) tendsto_id)
  have hf := (tendsto_const_nhds (x := log (c^N))).div_atTop hd
  filter_upwards [hn,hf.eventually (lt_mem_nhds (show b-T.g t < 0 by linarith))]
    with M hM hu
  obtain ⟨k,hk,⟨D⟩⟩ := hM
  exact lt_of_lt_of_le (by change b-T.g t < log (c^N)/(side M:ℝ) at hu; linarith)
    (repetition_bound h hw ht T hc hk D)

theorem limit_of_placements (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ T : Block p v w q r, Repeatable T) :
    Tendsto (fun m => normLog m p v w r t q) atTop (𝓝 (ceiling p v w q r t)) :=
  limit_of_repetition h hw hh hr ht (fun T => (he T).lower h hw ht)

end
end RenewalQEC.Distance.Surface.Square
