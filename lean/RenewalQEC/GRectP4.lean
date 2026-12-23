import RenewalQEC.GRectOrder

/-! # G.5. P4 over all centered odd widths and arbitrary heights -/
namespace RenewalQEC.Distance.Surface.Square.Rect
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m k : ℕ} {p v w q r t : ℝ}

open Filter Topology

/-- A centered rectangle in an ambient square. Only the middle 2*k+1 columns
are active. The top and bottom may be arbitrarily far apart relative to k. -/
structure Window (p v w q r : ℝ) where
  ambient : ℕ
  k : ℕ
  width : k ≤ ambient
  c : Choice ambient
  order : c.1.1 ≤ c.1.2
  top : odd c.2.1
  bottom : odd c.2.2
  upper : edgeSupport k (low c.1.1) c.2.1
  lower : edgeSupport k c.1.2.val c.2.2
  active : 0 < score p v w q r 0 k c

def Window.g (T : Window p v w q r) (t : ℝ) :=
  log (score p v w q r t T.k T.c)/(height T.c:ℝ)

def whole (T : Block p v w q r) : Window p v w q r where
  ambient := T.width
  k := T.width
  width := le_rfl
  c := T.cut
  order := T.order
  top := T.top
  bottom := T.bottom
  upper := full_support _ _
  lower := full_support _ _
  active := by rw [full_score];exact T.active

theorem whole_g (T : Block p v w q r) (t : ℝ) : (whole T).g t = T.g t := by
  simp only [Window.g,whole,full_score,Block.g]

variable (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)

def widen (T : Window p v w q r) : Block p v w q r where
  width := T.ambient
  cut := T.c
  order := T.order
  top := T.top
  bottom := T.bottom
  active := T.active.trans_le (le_cut h hw (by constructor <;> norm_num) _ _)

include h hw

theorem widen_g (T : Window p v w q r) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    T.g t ≤ (widen h hw T).g t := by
  have ha : 0 < score p v w q r t T.k T.c := shared_positive T.active t
  exact div_le_div_of_nonneg_right (log_le_log ha (le_cut h hw ht T.k T.c)) (Nat.cast_nonneg _)

theorem envelope (hh : bulk p r < 1/2) (hr : rho p r < 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsLUB (Set.range (fun T : Window p v w q r => T.g t)) (ceiling p v w q r t) := by
  have hs := block_lub h hw hh hr ht
  constructor
  · rintro _ ⟨T,rfl⟩
    exact (widen_g h hw T ht).trans (hs.1 ⟨_,rfl⟩)
  intro b hb
  apply hs.2
  rintro _ ⟨T,rfl⟩
  exact hb ⟨whole T,whole_g T t⟩

theorem all_rectangles_P4 (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun m => normLog m p v w r t q) atTop
      (𝓝 (sSup (Set.range (fun T : Window p v w q r => T.g t)))) := by
  obtain ⟨T⟩ := block_exists h hw hh hr
  have hn : (Set.range (fun T : Window p v w q r => T.g t)).Nonempty :=
    ⟨_,whole T,rfl⟩
  rw [(envelope h hw hh hr ht).csSup_eq hn]
  exact physical_P4 h hw hq hh hr ht


end
end RenewalQEC.Distance.Surface.Square.Rect
