import RenewalQEC.GExterior

/-! # G.5. Lower moment bound for every tilt at every odd width -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def K (p q r : ℝ) (x : Obs m) (o : Out m) :=
  ∑ z, if view z x = o then outside p q r z else 0

theorem K_one (p q r : ℝ) (x : Obs m) : ∑ o, K p q r x o = 1 := by
  unfold K
  rw [sum_comm]
  simp [outside_one]

theorem K_nn (h : Params p v q r) (x : Obs m) (o : Out m) : 0 ≤ K p q r x o :=
  sum_nonneg fun _ _ => ite_nonneg (outside_nn h _) le_rfl

theorem K_mass (p v q r : ℝ) (o : Out m) :
    ∑ x, K p q r x o * Line.joint v q 0 x = mass p v q r o := by
  have he := view_law p v q r (fun u => if u = o then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at he
  rw [he]
  simp only [K,sum_mul,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  exact sum_comm

theorem K_reversed (p v q r : ℝ) (o : Out m) :
    ∑ x, K p q r x o * Line.joint v q 0 (Line.opposite x) = mass p v q r (opposite o) := by
  have hi : Function.Involutive (@Line.opposite (2*m)) := by intro x; simp [Line.opposite]
  rw [← K_mass,← Equiv.sum_comp hi.toPerm
    (fun x => K p q r x (opposite o)*Line.joint v q 0 x)]
  refine sum_congr rfl fun x _ => ?_
  change _ = K p q r (Line.opposite x) (opposite o)*Line.joint v q 0 (Line.opposite x)
  simp only [K,view_opposite,opposite_twice.injective.eq_iff]

theorem reference (h : Params p v q r) (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) :
    Line.Valid v q 0 := ⟨h.recur,hq,by constructor <;> norm_num⟩

theorem lower_H (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (ht : t ∈ rangeT) (m : ℕ) :
    Line.H (side m) v w q 0 t ≤ H m p v w q r t := by
  have ha := reference h hq
  have hb := reference {h with recur := hw} hq
  rw [side,Line.H_joint ha hb ht]
  exact (channel ht (fun x => (Line.joint_pos ha x).le)
    (fun x => (Line.joint_pos hb (Line.opposite x)).le) (K_nn h)
    (K_one p q r) (fun o => (K_mass p v q r o).le) (fun o => (K_reversed p w q r o).le)).1

open Filter Topology in
theorem lower_limit (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (ht : t ∈ rangeT) : Line.slope v w q 0 t ≤ ceiling p v w q r t := by
  have ha := reference h hq
  have hb := reference {h with recur := hw} hq
  have hd : Tendsto side atTop atTop := tendsto_atTop_mono
    (fun m => show m ≤ side m by unfold side; omega) tendsto_id
  exact le_of_tendsto_of_tendsto ((Line.slope_limit ha hb ht).1.comp hd)
    (physical_P4 h hw ⟨hq.1,by linarith [hq.2]⟩ hh hr ht)
    (Eventually.of_forall fun m => div_le_div_of_nonneg_right
      (log_le_log (Line.H_pos ha hb _ _) (lower_H h hw hq ht m)) (Nat.cast_nonneg _))

end
end RenewalQEC.Distance.Surface.Square.Column
