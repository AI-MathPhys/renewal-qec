import RenewalQEC.GForwardMoment

/-! # G.4. The initial vectors represent the physical joint moment exactly -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ}
variable {v w q r t u a b c : ℝ}

def start (b : Bool) (z : Word n) : Record n :=
  (Fin.cons b (fun i => (z i).1),fun i => (z i).2)

def startEquiv (n : ℕ) : Bool × Word n ≃ Record n where
  toFun x := start x.1 x.2
  invFun z := (z.1 0,fun i => (z.1 i.succ,z.2 i))
  left_inv := by intro x; simp [start]
  right_inv := by
    intro z
    refine Prod.ext (funext fun i => ?_) rfl
    cases i using Fin.cases <;> simp [start]

theorem start_flip (b : Bool) (z : Word n) :
    opposite (start b z) = start (!b) (flip z) := by
  refine Prod.ext (funext fun i => ?_) rfl
  cases i using Fin.cases <;> simp [opposite,start,flip]

theorem start_value (v q r : ℝ) (b : Bool) (z : Word n) :
    joint v q r (start b z) = future v q r z (initial v r b) := by
  refine sum_congr rfl fun h _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [start,Fin.cons_zero,Fin.cons_succ,factors,initial,prod_mul_distrib,mul_assoc]

theorem start_sum (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) (n : ℕ) :
    H (n+1) v w q r t =
      ∑ b : Bool, value n v w q r t (initial v r b) (initial w r (!b)) := by
  rw [H_joint hv hw ht,← (startEquiv n).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun z _ => ?_
  change (joint v q r (start b z))^t * (joint w q r (opposite (start b z)))^(1-t) = _
  rw [start_flip,start_value,start_value]
  rfl

theorem initial_nn (hv : Valid v q r) (b : Bool) (i : Mask 2) :
    0 ≤ initial v r b i := measured_nn hv _

theorem initial_pos (hv : Valid v q r) (b : Bool) :
    0 < initial v r b (flat 2 false) := by
  have hh : 0 < initial v r b (masks 0) := by
    unfold initial
    rw [read_rows]
    have ht (x : Bool) : 0 < rows 0.03 v x 0 := by
      cases x <;> norm_num [rows] <;> linarith [hv.source.1,hv.source.2]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hv.late.2) (ht b))
      (mul_nonneg hv.late.1 (ht _).le)
  exact hh

/-- Coordinatewise upper and lower comparison including structural zeros. -/
def unitRow (v r : ℝ) (b : Bool) (i : Mask 2) : ℝ :=
  if 0 < initial v r b i then 1 else 0

theorem compare_initial (hv : Valid v q r) :
    ∃ C : ℝ, 0 < C ∧ ∀ b i,
      0 ≤ initial v r b i ∧ initial v r b i ≤ unitRow v r b i ∧
      unitRow v r b i ≤ C*initial v r b i := by
  let f (z : Site 2) := if 0 < initial v r z.2 z.1 then (initial v r z.2 z.1)⁻¹ else 1
  obtain ⟨k,_,hk⟩ := exists_max_image univ f univ_nonempty
  refine ⟨max 1 (f k),lt_max_of_lt_left one_pos,fun b i => ?_⟩
  have hh := initial_nn hv b i
  refine ⟨hh,?_⟩
  unfold unitRow
  split
  · rename_i hp
    have he : initial v r b i ≤ 1 := by
      rw [← measured_one 0.03 v r]
      exact single_le_sum (f := measured 0.03 v r) (fun z _ => measured_nn hv z) (mem_univ (i,b))
    refine ⟨he,(inv_le_iff_one_le_mul₀ hp).mp ?_⟩
    have hl := (hk (i,b) (mem_univ _)).trans (le_max_right (1:ℝ) (f k))
    simpa [f,hp] using hl
  rename_i hn
  exact ⟨le_of_not_gt hn,mul_nonneg (le_max_of_le_left zero_le_one) hh⟩

end
end RenewalQEC.Distance.Surface.Line.Grid
