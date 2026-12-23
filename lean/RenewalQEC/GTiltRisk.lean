import RenewalQEC.GReadResult

/-! # G.4–G.5. Consequences for the actual excess risks at the displayed rates -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

open Filter Topology Square
variable {a v w q r : ℝ}

theorem square_upper (hw : w ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : exp (exampleGamma w q) < a) :
    ∀ᶠ m : ℕ in atTop, excess m (1/10^16) 0.03 w q (1/10^20) < a^(side m) := by
  have h : Params (1/10^16) 0.03 q (1/10^20) :=
    ⟨tiny_bulk.1,by constructor <;> norm_num,⟨hq.1.le,hq.2.le⟩,tiny_bulk.2.1⟩
  filter_upwards [excess_root h hw hq tiny_bulk.2.2.1 tiny_bulk.2.2.2 a ha] with m hm
  have hp := (physical_sandwich h hw hq m).2.1
  have hs : 0 < (side m:ℝ) := by unfold side; positivity
  have hu := rpow_lt_rpow (rpow_nonneg hp _) hm hs
  rwa [rpow_inv_rpow hp hs.ne',rpow_natCast] at hu

theorem square_lower (hw : w ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : 1 < a) (hb : a < exp (exampleGamma w q)) :
    ∀ᶠ m : ℕ in atTop, a^(side m) < excess m (1/10^16) 0.03 w q (1/10^20) := by
  have h : Params (1/10^16) 0.03 q (1/10^20) :=
    ⟨tiny_bulk.1,by constructor <;> norm_num,⟨hq.1.le,hq.2.le⟩,tiny_bulk.2.1⟩
  have hg := one_lt_exp_iff.mp (ha.trans hb)
  have ht := (positive_rate h hw hq tiny_bulk.2.2.1 tiny_bulk.2.2.2 hg).2.2
  filter_upwards [ht.eventually_const_lt hb] with m hm
  have hp := (physical_sandwich h hw hq m).2.1
  have hs : 0 < (side m:ℝ) := by unfold side; positivity
  have hu := rpow_lt_rpow (zero_le_one.trans ha.le) hm hs
  rwa [rpow_inv_rpow hp hs.ne',rpow_natCast] at hu

theorem line_upper (hv : Valid v q r) (hw : Valid w q r) (ha : B v w q r < a) :
    ∀ᶠ i : ℕ in atTop, risk i v w q r < a^(i+1) := by
  filter_upwards [(line_result hv hw).2.2 a ha] with i hi
  have hu := rpow_lt_rpow (rpow_nonneg (risk_nn hv hw i) _) hi (d_pos i)
  rwa [rpow_inv_rpow (risk_nn hv hw i) (d_pos _).ne',d,rpow_natCast] at hu


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
