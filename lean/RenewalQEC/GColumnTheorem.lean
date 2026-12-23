import RenewalQEC.GStripMinimax
import RenewalQEC.GLineResult

/-! # D.1 and D.3. Explicit limsup and the full localized-column theorem. -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Filter Topology
open scoped Classical
variable {p v w q r : ℝ}

theorem root_limsup {f : ℕ → ℝ} {b : ℝ} (hn : ∀ n, 0 ≤ f n)
    (hu : ∀ a, b < a → ∀ᶠ n in atTop, f n < a) : limsup f atTop ≤ b := by
  have hc : atTop.IsBoundedUnder (· ≥ ·) f := isBoundedUnder_of ⟨0,hn⟩
  apply forall_gt_iff_le.mp
  intro x hx
  obtain ⟨a,ha,hx'⟩ := exists_between hx
  exact lt_of_le_of_lt (limsup_le_of_le hc.isCoboundedUnder_le
    ((hu a ha).mono fun _ h => h.le)) hx'

theorem Line.readout_limsup (hv : Line.Valid v q r) (hw : Line.Valid w q r) :
    limsup (fun n => Line.risk n v w q r ^ (Line.d n)⁻¹) atTop ≤ Line.B v w q r :=
  root_limsup (fun n => rpow_nonneg (Line.risk_nn hv hw n) _) (Line.line_result hv hw).2.2

namespace Square

theorem localized_column (hp : p ∈ Set.Ioc (0:ℝ) 0.01)
    (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) (1/2)) (hl : r ∈ Set.Ioo (0:ℝ) (1/2))
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    TendstoUniformlyOn (fun m t => log (H m p v w q r t)/(side m:ℝ))
      (ceiling p v w q r) atTop (Set.Icc (0:ℝ) 1) ∧
    ContinuousOn (ceiling p v w q r) (Set.Icc (0:ℝ) 1) ∧
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (ceiling p v w q r) ∧
    (∀ (B C : ℕ → ℝ) (b c : ℝ),
      Tendsto (fun m => B m/(side m:ℝ)) atTop (𝓝 b) →
      Tendsto (fun m => C m/(side m:ℝ)) atTop (𝓝 c) →
      Tendsto (fun m => log (weighted m p v w q r (B m) (C m))/(side m:ℝ)) atTop
        (𝓝 (least (normalized (ceiling p v w q r) b c)))) ∧
    (∀ i ∈ ({v,w} : Set ℝ), Tendsto (fun m => log (optimal m p i q r)/(side m:ℝ)) atTop
      (𝓝 (ceiling p i i q r (1/2)))) ∧
    Tendsto (fun m => log (Z m p v w q r)/(side m:ℝ)) atTop (𝓝 (gamma p v w q r)) ∧
    Tendsto (fun m => log (1+excess m p v w q r)/(side m:ℝ)) atTop
      (𝓝 (max 0 (gamma p v w q r))) ∧
    limsup (fun m => excess m p v w q r ^ (side m:ℝ)⁻¹) atTop ≤ exp (gamma p v w q r) := by
  have hq' : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hq.1,by linarith [hq.2]⟩
  have h : Params p v q r := ⟨⟨hp.1,by linarith [hp.2],by constructor <;> norm_num⟩,
    hv,Set.Ioo_subset_Icc_self hq',hl.1,by linarith [hl.2]⟩
  refine ⟨physical_uniform h hw hq' hh hr,ceiling_cont h hw hq' hh hr,
    ceiling_convex h hw hh hr,fun _ _ _ _ hb hc => physical_P3 h hw hq' hh hr hb hc,?_,
    (Z_limit h hw hq' hh hr).2,physical_excess h hw hq' hh hr,
    root_limsup (fun m => rpow_nonneg (physical_sandwich h hw hq' m).2.1 _)
      (excess_root h hw hq' hh hr)⟩
  intro i hi
  have hi' : i ∈ Set.Ioo (0:ℝ) 1 := (Set.insert_subset hv (Set.singleton_subset_iff.mpr hw)) hi
  exact oracle_limit {h with recur := hi'} hq' hh hr

end Square
end
end RenewalQEC.Distance.Surface
