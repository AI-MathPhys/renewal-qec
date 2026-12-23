import RenewalQEC.GBlocks
import RenewalQEC.GVariational

/-! # G.5. One side of the limiting comparison and its uniform error -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {p v w q r t : ℝ}

def overhead (C : ℕ) (B : ℝ) (m : ℕ) :=
  (log ((choices m (cap C m)).card:ℝ)+log 2+2*B*√(side m:ℝ))/(side m:ℝ)

theorem overhead_zero (C : ℕ) (B : ℝ) : Tendsto (overhead C B) atTop (𝓝 0) := by
  have hd : Tendsto (fun m => (side m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ side m by unfold side; omega) tendsto_id)
  have h1 := (tendsto_const_nhds (x := log 2)).div_atTop hd
  have h2 := (tendsto_const_nhds (x := 2*B)).div_atTop (Real.tendsto_sqrt_atTop.comp hd)
  have hh := ((count_limit C).add h1).add h2
  rw [add_zero,add_zero] at hh
  refine hh.congr (fun m => ?_)
  change _ + log 2/(side m:ℝ) + 2*B/√(side m:ℝ) = _
  unfold overhead
  rw [add_div,add_div]
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  have hs := sqrt_pos.mpr hp
  congr 1
  rw [div_eq_div_iff hs.ne' hp.ne',mul_assoc (2*B),← sq,sq_sqrt hp.le]

theorem ceiling_box (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ B : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, -B ≤ ceiling p v w q r t ∧ ceiling p v w q r t ≤ 0 := by
  obtain ⟨T⟩ := block_exists h hw hh hr
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) T.cont.continuousOn
  refine ⟨-T.g s,fun t ht => ?_⟩
  have hu := block_lub h hw hh hr ht
  rw [neg_neg]
  exact ⟨(hs ht).trans (hu.1 (Set.mem_range_self T)),hu.2
    (Set.forall_mem_range.mpr (fun U => U.sign h hw ht))⟩

theorem finite_upper (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ (C : ℕ) (B : ℝ), ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      normLog m p v w r t q ≤ ceiling p v w q r t + overhead C B m := by
  obtain ⟨C,hC⟩ := physical_P7 h hw hh hr
  obtain ⟨B,hB⟩ := ceiling_box h hw hh hr
  refine ⟨C,B,fun m t ht => ?_⟩
  obtain ⟨i,hi,⟨ho,hn,h1,h2⟩,hp,he⟩ := hC m t ht
  let T : Block p v w q r := ⟨m,i,ho,h1,h2,block_pos hp 0⟩
  have hg : T.g t ≤ ceiling p v w q r t :=
    (block_lub h hw hh hr ht).1 (Set.mem_range_self T)
  have hd : (1:ℝ) ≤ (side m:ℝ) := by exact_mod_cast (show 1 ≤ side m by unfold side; omega)
  have ha : (side m:ℝ) - 2*√(side m:ℝ) ≤ (height i:ℝ) := by
    have hx : (side m:ℝ) ≤ (height i:ℝ)+2*(depth m:ℝ) := by exact_mod_cast hn
    linarith [(depth_bounds m).2.2.1]
  have hj : 0 < ((choices m (cap C m)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  have ht' : (height i:ℝ)*T.g t = log (blockH p v w q r t i) :=
    mul_div_cancel₀ _ T.size.ne'
  refine height_correction hd ha hg (hB t ht).2 (hB t ht).1 T.size.le hj
    (H_pos h hw ht m) ?_
  rw [ht',exp_log hp]
  exact he

theorem limit_of_repetition (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (repeatable : ∀ T : Block p v w q r, ∀ b < T.g t,
      ∀ᶠ m : ℕ in atTop, b < normLog m p v w r t q) :
    Tendsto (fun m => normLog m p v w r t q) atTop (𝓝 (ceiling p v w q r t)) := by
  obtain ⟨C,B,he⟩ := finite_upper h hw hh hr
  exact P4 (block_lub h hw hh hr ht) (overhead_zero C B)
    (Eventually.of_forall fun m => he m t ht) repeatable

end
end RenewalQEC.Distance.Surface.Square
