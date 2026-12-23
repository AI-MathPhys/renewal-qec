import RenewalQEC.GIntervalP10

/-! # G.5. Terminal probabilities and the intermediate zero mask at bulk sites -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def terminalRate (p v r : ℝ) := r + (1-2*r)*p*(3-2*v)

theorem early_zero (p v r : ℝ) :
    ∑ b, measured p v r (flat 2 false,b) = 1-2*p := by
  change ∑ b, measured p v r (Line.masks 0,b) = _
  simp [Line.read_rows,Line.rows]
  ring

theorem terminal_law (p v r : ℝ) (b : Bool) :
    ∑ u, measured p v r (u,b) = bern (terminalRate p v r) b := by
  have hi : Function.Injective Line.masks := by
    intro i j h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have he : ∑ u, measured p v r (u,b) =
      ∑ i : Fin 3, measured p v r (Line.masks i,b) := by
    rw [← sum_image (f := fun u => measured p v r (u,b)) hi.injOn]
    refine (sum_subset (subset_univ _) ?_).symm
    intro u _ hu
    exact Line.missing_mask p v r b u (by simpa using hu)
  rw [he]
  cases b <;> simp [Fin.sum_univ_succ,Line.read_rows,Line.rows,bern,terminalRate] <;> ring

theorem bulk_bounds (h : Params p v q r) (hr : r ≤ p) :
    terminalRate p 0.03 r ∈ Set.Icc (0:ℝ) (4*p) ∧ terminalRate p 0.03 r ≤ 1 := by
  have he (b : Bool) : 0 ≤ bern (terminalRate p 0.03 r) b := by
    rw [← terminal_law]
    exact sum_nonneg fun _ _ => measured_nonneg h.bulk h.late _
  refine ⟨⟨he true,?_⟩,sub_nonneg.mp (he false)⟩
  unfold terminalRate
  nlinarith [h.late.1,h.bulk.1,mul_pos h.late.1 h.bulk.1]

theorem edge_charge {a : ℝ} (_ha : a ∈ Set.Icc (0:ℝ) 1) :
    ∑ b, √(bern a b * bern a (!b)) = 2*√(a*(1-a)) := by
  simp [bern,mul_comm (1-a) a,two_mul]

theorem bulk_charge (h : Params p v q r) (hr : r ≤ p) :
    ∑ b, √(bern (terminalRate p 0.03 r) b * bern (terminalRate p 0.03 r) (!b)) ≤ 4*√p := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := bulk_bounds h hr
  rw [edge_charge ⟨ha,hc⟩,show 4*√p = 2*√(4*p) by
    rw [sqrt_mul (by norm_num),show √(4:ℝ) = 2 by rw [sqrt_eq_iff_eq_sq] <;> norm_num]
    ring]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    ((mul_le_of_le_one_right ha (sub_le_self _ ha)).trans hb)) (by norm_num)

end
end RenewalQEC.Distance.Surface.Square.Column
