import RenewalQEC.GRectShape

/-! # G.5. Profile regularity and P5 for arbitrary centered rectangles -/
namespace RenewalQEC.Distance.Surface.Square.Rect
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m k : ℕ} {p v w q r t : ℝ}

open Filter Topology

theorem Window.size (T : Window p v w q r) : 0 < (height T.c:ℝ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_succ_of_le T.order))

theorem Window.cont (T : Window p v w q r) : Continuous T.g :=
  (shared_log_cont T.active).div_const _

theorem Window.convex (T : Window p v w q r) : ConvexOn ℝ (Set.Icc (0:ℝ) 1) T.g := by
  have hh : ConvexOn ℝ (Set.Icc (0:ℝ) 1)
      (fun t => log (score p v w q r t T.k T.c)) := shared_convex T.active
  refine ⟨hh.1,?_⟩
  intro x hx y hy a b ha hb he
  have hi := div_le_div_of_nonneg_right (hh.2 hx hy ha hb he) T.size.le
  simpa only [Window.g,smul_eq_mul,add_div,mul_div_assoc] using hi

theorem Window.sign (T : Window p v w q r) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : T.g t ≤ 0 :=
  (widen_g h hw T ht).trans ((widen h hw T).sign h hw ht)

theorem all_rectangles_P5 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (T : Window p v w q r) (b : ℝ) (hb : b < T.g t) :
    ∀ᶠ M : ℕ in atTop, b < normLog M p v w r t q :=
  physical_P5 h hw hq ht (widen h hw T) b (hb.trans_le (widen_g h hw T ht))


end
end RenewalQEC.Distance.Surface.Square.Rect
