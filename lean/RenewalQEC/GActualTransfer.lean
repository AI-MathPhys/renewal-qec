import RenewalQEC.GPhysicalP9
import RenewalQEC.GPhysicalCrossing
import RenewalQEC.GTransfer

/-! # G.5. Physical normalized comparison from just the finite upper path estimates -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}
open Filter Topology

def Upper (p v w q r C k : ℝ) :=
  ∀ᶠ m in atTop, H m p v w q r (1/2) / Line.H (side m) v w q 0 (1/2) ≤
    exp (C+(side m:ℝ)*k)

def halfRatio (v w q : ℝ) := Line.L v w q 0 (1/2) /
  √(Line.L v v q 0 (1/2)*Line.L w w q 0 (1/2))

variable {C k : ℝ}

theorem half_comparison (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (hu : Upper p v w q r C k) :
    Line.slope v w q 0 (1/2) ≤ ceiling p v w q r (1/2) ∧
    ceiling p v w q r (1/2) ≤ Line.slope v w q 0 (1/2)+k := by
  have hv := reference h hq
  have hx := reference {h with recur := hw} hq
  have ht : (1/2:ℝ) ∈ rangeT := by constructor <;> norm_num
  have hd : Tendsto side atTop atTop := tendsto_atTop_mono
    (fun m => show m ≤ side m by unfold side; omega) tendsto_id
  refine path_limit (c := C) side_large (by intro m; unfold side; positivity)
    (H_pos h hw ht) (fun m => Line.H_pos hv hx (side m) (1/2))
    (physical_P4 h hw ⟨hq.1,by linarith [hq.2]⟩ hh hr ht)
    ((Line.slope_limit hv hx ht).1.comp hd) ?_
  filter_upwards [hu] with m hm
  exact ⟨(one_le_div (Line.H_pos hv hx _ _)).mpr (lower_H h hw hq ht m),hm⟩

theorem transfer (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (h1 : Upper p v v q r C k) (h2 : Upper p w w q r C k) (h3 : Upper p v w q r C k) :
    exp (-k)*Line.B v w q 0 ≤ exp (gamma p v w q r) ∧
      exp (gamma p v w q r) ≤ exp k*halfRatio v w q := by
  have hx := reference h hq
  have hy := reference {h with recur := hw} hq
  obtain ⟨t,ht,hm,he⟩ := gamma_at h hw ⟨hq.1,by linarith [hq.2]⟩ hh hr
  obtain ⟨u,hu,hn,hf⟩ := Line.rate_at hx hy (Line.slope v v q 0 (1/2)) (Line.slope w w q 0 (1/2))
  rw [Line.B,Line.gamma,hf,he,halfRatio,← mul_div_assoc]
  exact square_transfer ht hu hm hn (half_comparison h h.recur hq hh hr h1)
    (half_comparison {h with recur := hw} hw hq hh hr h2)
    (fun _ ht => lower_limit h hw hq hh hr ht) (half_comparison h hw hq hh hr h3).2

end
end RenewalQEC.Distance.Surface.Square.Column
