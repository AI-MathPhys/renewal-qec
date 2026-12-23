import RenewalQEC.GPhysicalOracle

/-! # G.5. A physical upper bound on relative minimax excess -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {p v w q r t : ℝ}

def excess (m : ℕ) (p v w q r : ℝ) := minimax (table m p v q r) (table m p w q r)
def crossMass (m : ℕ) (p v w q r : ℝ) := Comparison.U (table m p v q r) (table m p w q r)
def oracleRatio (m : ℕ) (p v w q r t : ℝ) :=
  H m p v w q r t / ((optimal m p v q r)^t*(optimal m p w q r)^(1-t))

theorem tilt_quotient {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ rangeT) : min (a/x) (b/y) ≤ a^t*b^(1-t)/(x^t*y^(1-t)) := by
  refine (between ht (div_nonneg ha hx.le) (div_nonneg hb hy.le)).1.trans_eq ?_
  rw [weight,div_rpow ha hx.le,div_rpow hb hy.le,div_mul_div_comm]

theorem cross_upper (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ rangeT) (m : ℕ) :
    crossMass m p v w q r ≤ oracleRatio m p v w q r t := by
  have h' : Params p w q r := {h with recur := hw}
  unfold oracleRatio H SuppG.moment crossMass Comparison.U
  rw [Fintype.sum_prod_type,sum_div]
  refine sum_le_sum fun y _ => ?_
  rw [sum_div]
  exact sum_le_sum fun b _ => tilt_quotient (mass_nonneg h (y,b))
    (mass_nonneg h' (opposite (y,b))) (optimal_pos h hq m) (optimal_pos h' hq m) ht

theorem physical_sandwich (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) :
    crossMass m p v w q r / 2 ≤ 1 + excess m p v w q r ∧
    0 ≤ excess m p v w q r ∧ excess m p v w q r ≤ crossMass m p v w q r := by
  have h' : Params p w q r := {h with recur := hw}
  exact Comparison.sandwich (P := table m p v q r) (Q := table m p w q r)
    (fun _ _ => mass_nonneg h _) (fun _ _ => mass_nonneg h' _)
    (optimal_pos h hq m) (optimal_pos h' hq m)

theorem oracle_ratio_limit (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (ht : t ∈ rangeT) :
    (∀ m, 0 < oracleRatio m p v w q r t) ∧
    Tendsto (fun m => log (oracleRatio m p v w q r t)/(side m:ℝ)) atTop
      (𝓝 (gammaObj p v w q r t)) := by
  have h' : Params p w q r := {h with recur := hw}
  have hi (m) := z_algebra (H_pos h hw ht m) (optimal_pos h hq m) (optimal_pos h' hq m)
    t (side m:ℝ)
  refine ⟨fun m => (hi m).1,?_⟩
  have he := ((physical_P4 h hw hq hh hr ht).sub
    ((oracle_limit h hq hh hr).const_mul t)).sub
    ((oracle_limit h' hq hh hr).const_mul (1-t))
  exact he.congr (fun m => (hi m).2.symm)

theorem excess_root (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∀ a, exp (gamma p v w q r) < a → ∀ᶠ m : ℕ in atTop,
      excess m p v w q r ^ (side m:ℝ)⁻¹ < a := by
  obtain ⟨t,ht,_,he⟩ := gamma_at h hw hq hh hr
  obtain ⟨ho,hf⟩ := oracle_ratio_limit h hw hq hh hr ht
  rw [← he] at hf
  intro a ha
  filter_upwards [((Real.continuous_exp.tendsto _).comp hf).eventually_lt_const ha] with m hm
  obtain ⟨_,hx,hu⟩ := physical_sandwich h hw hq m
  refine (rpow_le_rpow hx (hu.trans (cross_upper h hw hq ht m))
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_lt ?_
  rw [rpow_def_of_pos (ho m),← div_eq_mul_inv]
  exact hm

end
end RenewalQEC.Distance.Surface.Square
