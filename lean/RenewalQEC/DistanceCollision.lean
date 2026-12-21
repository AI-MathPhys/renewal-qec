import RenewalQEC.DistancePlateau

/-! # A.7. Exact second-order coefficients for readout collisions

For these records every history has degree at least two. The contributing
histories of a given logical class all have the same number of readout
flips, so the coefficient is a monomial for every fixed readout slope.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau

def reject (w k : ℕ) (y : Obs) (b : Bool) (x : Path) : ℕ :=
  if degree y b x < 2 ∨ (degree y b x = 2 ∧ score w y b x ≠ 0 ∧ flips y x ≠ k) then 1 else 0

def valid (w : ℕ) (y : Obs) (b : Bool) (k : ℕ) :=
  grid (fun z => reject w k y b (pathOf z)) = 0

instance (w : ℕ) (y : Obs) (b : Bool) (k : ℕ) : Decidable (valid w y b k) := by
  unfold valid; infer_instance

theorem valid_path {w : ℕ} {y : Obs} {b : Bool} {k : ℕ} (h : valid w y b k) (x : Path) :
    2 ≤ degree y b x ∧ (degree y b x = 2 → score w y b x ≠ 0 → flips y x = k) := by
  rw [valid,grid_sum,pathOf.sum_comp (reject w k y b)] at h
  have he : reject w k y b x = 0 := Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _) |>.mp h x (Finset.mem_univ x)
  simpa [reject] using he

theorem monomial_path (c : ℝ) {v : ℝ → ℝ} {w : ℕ} (hw : w ≤ 4)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (w/4:ℝ))) {y : Obs} {b : Bool} {k : ℕ}
    (h : valid w y b k) (x : Path) :
    Tendsto (scaledPath c v y b x) (𝓝[>] 0) (𝓝 ((lo w y b x : ℝ)/64 * c^k)) := by
  obtain ⟨hd,hk⟩ := valid_path h x
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hp.pow (degree y b x-2)).mul (weight_limit c hw hv y b x)
  have he : (0:ℝ)^(degree y b x-2) * ((score w y b x : ℝ)/64*c^(flips y x)) =
      (lo w y b x : ℝ)/64 * c^k := by
    rcases hd.eq_or_lt with e|e
    · by_cases hz : score w y b x = 0
      · simp [lo,← e,hz]
      · simp [lo,← e,hk e.symm hz]
    · simp [lo,e.ne',not_lt.mpr hd,zero_pow (by omega : degree y b x - 2 ≠ 0)]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp'
  change 0 < p at hp'
  rw [scaledPath,factorization,eq_div_iff (by positivity),mul_right_comm,← pow_add,
    Nat.sub_add_cancel hd]

theorem monomial_row (c : ℝ) {v : ℝ → ℝ} {w : ℕ} (hw : w ≤ 4)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (w/4:ℝ))) {y : Obs} {b : Bool} {k m : ℕ}
    (h : valid w y b k) (hm : (counts y b w).1 = m) :
    Tendsto (fun p => scaledRow c v p y b) (𝓝[>] 0) (𝓝 ((m:ℝ)/64 * c^k)) := by
  rw [← hm,counts_exact]
  simp only [rowLo,Nat.cast_sum,Finset.sum_div,Finset.sum_mul,scaledRow,raw,experiment]
  exact tendsto_finsetSum _ fun x _ => monomial_path c hw hv h x

end Plateau
end
end RenewalQEC.Distance
