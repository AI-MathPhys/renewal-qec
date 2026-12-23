import RenewalQEC.GProfile
import RenewalQEC.GLipschitzQ

/-! # G.5. The physical family of exposed rectangles and its envelope -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {p v w q r t : ℝ} {m : ℕ}

structure Block (p v w q r : ℝ) where
  width : ℕ
  cut : Choice width
  order : cut.1.1 ≤ cut.1.2
  top : odd cut.2.1
  bottom : odd cut.2.2
  active : 0 < blockH p v w q r 0 cut

theorem report_one (p v q r : ℝ) (a b : Axis m) :
    ∑ y, F p v q r a b y = 1 := by
  unfold F bill
  rw [sum_comm]
  simp [raw_one]

theorem report_nn (h : Params p v q r) (a b : Axis m) (y : Report m) :
    0 ≤ F p v q r a b y :=
  by
    unfold F bill
    refine sum_nonneg fun s _ => ?_
    split
    · exact raw_nonneg h _
    exact le_rfl

theorem block_cap (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (i : Choice m) (ht : t ∈ Set.Icc (0:ℝ) 1) : blockH p v w q r t i ≤ 1 := by
  exact shared_cap (report_nn h i.1.1 i.1.2)
    (fun y => report_nn {h with recur := hw} i.1.1 i.1.2 (shift i y))
    (report_one _ _ _ _ _ _)
    ((Equiv.sum_comp (shift_twice i).toPerm _).trans (report_one _ _ _ _ _ _)) ht

theorem block_pos {i : Choice m} (h : 0 < blockH p v w q r t i) (u : ℝ) :
    0 < blockH p v w q r u i :=
  shared_positive (a := F p v q r i.1.1 i.1.2)
    (b := fun y => F p w q r i.1.1 i.1.2 (shift i y)) h u

def Block.g (T : Block p v w q r) (t : ℝ) :=
  log (blockH p v w q r t T.cut)/(height T.cut:ℝ)

theorem Block.size (T : Block p v w q r) : 0 < (height T.cut:ℝ) := by
  exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_succ_of_le T.order))

theorem Block.sign (T : Block p v w q r) (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : T.g t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (log_nonpos (block_pos T.active t).le (block_cap h hw _ ht)) T.size.le

theorem Block.cont (T : Block p v w q r) : Continuous T.g := by
  have hc : Continuous (fun t => blockH p v w q r t T.cut) :=
    shared_cont (F p v q r T.cut.1.1 T.cut.1.2)
      (fun y => F p w q r T.cut.1.1 T.cut.1.2 (shift T.cut y))
  exact (hc.log (fun t => (block_pos T.active t).ne')).div_const _

theorem Block.convex (T : Block p v w q r) : ConvexOn ℝ (Set.Icc (0:ℝ) 1) T.g := by
  have hh : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun t => log (blockH p v w q r t T.cut)) :=
    shared_convex (a := F p v q r T.cut.1.1 T.cut.1.2)
      (b := fun y => F p w q r T.cut.1.1 T.cut.1.2 (shift T.cut y)) (t := 0) T.active
  refine ⟨hh.1,?_⟩
  intro x hx y hy a b ha hb he
  have hi := div_le_div_of_nonneg_right (hh.2 hx hy ha hb he) T.size.le
  simpa only [Block.g,smul_eq_mul,add_div,mul_div_assoc] using hi

def ceiling (p v w q r t : ℝ) :=
  sSup (Set.range (fun T : Block p v w q r => T.g t))

theorem block_exists (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) : Nonempty (Block p v w q r) := by
  obtain ⟨_,hc⟩ := physical_P7 h hw hh hr
  obtain ⟨i,_,⟨ho,_,ht,hb⟩,hp,_⟩ := hc 0 0 (by constructor <;> norm_num)
  exact ⟨⟨0,i,ho,ht,hb,hp⟩⟩

theorem block_lub (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsLUB (Set.range (fun T : Block p v w q r => T.g t)) (ceiling p v w q r t) := by
  letI := block_exists h hw hh hr
  exact isLUB_csSup (Set.range_nonempty _) ⟨0,Set.forall_mem_range.mpr
    (fun T => T.sign h hw ht)⟩

end
end RenewalQEC.Distance.Surface.Square
