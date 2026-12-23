import RenewalQEC.GPhysicalSlope

/-! # G.5. Uniformity in the early readout parameter -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {p v w q r t : ℝ}

theorem uniform_mean (hp : valid p 0.03) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hl : r ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      meanD m p v w q r t ≤ ((C:ℝ)+1)*side m := by
  have hx : 0 ≤ rho p r := by unfold rho; positivity
  obtain ⟨n,hn⟩ := pick_length hx hr
  obtain ⟨a,ha⟩ := exists_nat_gt (2*bound v w r+2)
  have hb : 0 ≤ bound v w r := (ratio_nonneg hv hw hl).trans (le_max_left _ _)
  have h1 : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ (a:ℝ) by linarith)
  let C := (2+a)*(4*2^n+1)^2
  refine ⟨C,fun m q hq t ht => ?_⟩
  have h : Params p v q r := ⟨hp,hv,hq,hl⟩
  have hk : side m ≤ a*side m := by simpa using Nat.mul_le_mul_right (side m) h1
  have hd : (1:ℝ) ≤ (side m:ℝ) := by exact_mod_cast (show 1 ≤ side m by unfold side; omega)
  have ht' : (∑ z : Out m × Pair m, if C*side m < disagreements (coupled z.2)
      then tiltMass m p v w q r t z else 0) ≤ exp (-(side m:ℝ)) := by
    rw [show C*side m = (2*side m+a*side m)*(4*2^n+1)^2 by unfold C; ring]
    refine (tail_raw h hw ht hh hk n).trans (exponential hd ?_ ?_ hn)
    · rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right ha.le (by positivity)
    · unfold penalty; positivity
  have hu := expected_disagreements (C := (C:ℝ)) (d := (side m:ℝ)) _
    (fun z => (disagreements (coupled z.2):ℝ)) (tilt_nn h hw ht) (tilt_one h hw ht m)
    (fun z => C*side m < disagreements (coupled z.2)) (by positivity)
    (fun z => by dsimp only; exact_mod_cast disagreements_cap (coupled z.2))
    (fun z hz => by dsimp only; exact_mod_cast not_lt.mp hz) ht'
  refine hu.trans ?_
  rw [add_mul,one_mul,exp_neg,← div_eq_mul_inv]
  exact add_le_add le_rfl ((div_le_iff₀ (exp_pos _)).mpr (by
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (side m:ℝ)]) (by positivity)))

def normLog (m : ℕ) (p v w r t q : ℝ) := log (H m p v w q r t)/(side m:ℝ)

theorem differentiable_q (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : 0 < q) (hu : 0 < 1-2*q) (t : ℝ) (m : ℕ) :
    DifferentiableAt ℝ (normLog m p v w r t) q := by
  let P (a : ℝ) (o : Out m) := mass p v a r o
  let Q (a : ℝ) (o : Out m) := mass p w a r (opposite o)
  have hq' : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hq,by linarith⟩
  have hQ (o : Out m) : HasDerivAt (fun a => Q a o) (slope flipOut (Q q) q o) q :=
    mass_slope p w r hu (opposite o)
  exact (log_slope flipOut P Q t (attainable h hq')
    (fun _ => attainable {h with recur := hw} hq' _) (mass_slope p v r hu)
    hQ).differentiableAt.div_const _

end
end RenewalQEC.Distance.Surface.Square
