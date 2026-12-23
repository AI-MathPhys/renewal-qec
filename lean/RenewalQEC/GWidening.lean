import RenewalQEC.GStripCost

/-! # G.5. Uniform recovery for any diverging strip width -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

open Filter Topology
variable {V : Finset ℝ} {t : ℝ}

theorem area_bound (s : Region m) (hV : V.Nonempty) (h : Good p v q r)
    (hv : v ∈ V) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hg : Gap V p r t)
    (hm : 1 ≤ m) (hw : 16 ≤ width s) :
    cost s hV p q r v ≤ 2*exp (-(t^2/24)*((2*(m:ℝ)+1)*width s)) := by
  have hl : (2*(m:ℝ)+1)*width s ≤ 24*size s := by exact_mod_cast enough s hm hw
  refine (absolute_bound s hV h hv ht hg).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg t)]

theorem growing (S : ∀ m, Region m) (hw : Tendsto (fun m => width (S m)) atTop atTop)
    (c : ℕ) : ∀ᶠ m in atTop, c*m ≤ size (S m) := by
  filter_upwards [hw.eventually (eventually_ge_atTop (16+24*c)),eventually_ge_atTop 1]
    with m hm hm'
  have hh := enough (S m) hm' (by omega)
  have hu := Nat.mul_le_mul (show m ≤ 2*m+1 by omega) (show 24*c ≤ width (S m) by omega)
  rw [show m*(24*c) = 24*(c*m) by ring] at hu
  omega

theorem dominates (S : ∀ m, Region m) (hw : Tendsto (fun m => width (S m)) atTop atTop)
    (ht : 0 < t) :
    Tendsto (fun m => 2*exp (-(t^2))^size (S m) / 0.03^(2*m+1)) atTop (𝓝 0) := by
  have ha := (exp_pos (-(t^2))).le
  have hu : exp (-(t^2)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos ht))
  have h := superlinear_decay ha hu (by norm_num : (0:ℝ) < 0.03^2) (growing S hw)
    (D := fun m => exp (-(t^2))^size (S m)/(0.03^2)^m)
    (Eventually.of_forall fun _ => ⟨by positivity,le_rfl⟩)
  have hh := h.const_mul (2/0.03)
  rw [mul_zero] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [pow_succ (0.03:ℝ) (2*m),pow_mul (0.03:ℝ) 2 m]
  ring

/-- Arbitrary placements and diverging widths. The same decoder is used at every law. -/
theorem widening (S : ∀ m, Region m) (hw : Tendsto (fun m => width (S m)) atTop atTop)
    (hV : V.Nonempty) (h : ∀ v ∈ V, Good p v q r) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ m in atTop, ∀ v ∈ V, cost (S m) hV p q r v ≤
        2*exp (-c*((2*(m:ℝ)+1)*width (S m)))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ v ∈ V,
        0 ≤ excess (S m) hV p q r v ∧ excess (S m) hV p q r v < ε := by
  obtain ⟨t,ht,hg⟩ := list_gap hV h
  refine ⟨t^2/24,div_pos (sq_pos_of_pos ht.1) (by norm_num),?_,?_⟩
  · filter_upwards [hw.eventually (eventually_ge_atTop 16),eventually_ge_atTop 1]
      with m hm hm' v hv
    exact area_bound _ _ (h v hv) hv ht hg hm' hm
  intro ε hε
  filter_upwards [(dominates S hw ht.1).eventually_lt_const hε] with m hm v hv
  obtain ⟨hl,hu⟩ := relative_bound (S m) hV (h v hv) hv ht hg
  exact ⟨hl,hu.trans_lt hm⟩

end
end RenewalQEC.Distance.Surface.Square.Strip
