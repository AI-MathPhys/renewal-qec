import RenewalQEC.GGridRate

/-! # G.4. Positive row comparisons for finite transition systems -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Graph
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
variable {v w q r t u a b c : ℝ}
variable (G : Graph I J)

theorem lower {z : I → ℝ} (hz : ∀ i, 0 < z i) (ha : 0 ≤ a)
    (h : ∀ i, a*z i ≤ G.step t z i) : a ≤ G.radius t := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ z univ_nonempty
  have he (n : ℕ) (i : I) : a^n*z i ≤ z k * G.walk t n i := by
    induction n generalizing i with
    | zero =>
      rw [walk,pow_zero,one_mul,mul_one]
      exact hk i (mem_univ _)
    | succ n ih =>
      rw [walk,pow_succ,mul_assoc]
      refine (mul_le_mul_of_nonneg_left (h i) (pow_nonneg ha n)).trans ?_
      rw [← G.linear,← G.linear]
      exact G.monotone t ih i
  refine le_csInf (G.inhabited_bounds t) ?_
  rintro b ⟨hb,C,hC,hb'⟩
  have hh (n : ℕ) : a^n ≤ C*b^n := by
    refine le_of_mul_le_mul_left ?_ (hz k)
    rw [mul_comm (z k) (a^n)]
    exact (he n k).trans (mul_le_mul_of_nonneg_left (hb' n k) (hz k).le)
  by_contra! hn
  have hp := hb.trans_lt hn
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hp.le)
    ((div_lt_one hp).mpr hn)
  obtain ⟨n,hx⟩ := ((hu.const_mul C).eventually_lt_const (show C*0 < 1 by simp)).exists
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hp n),one_mul] at hx
  exact hx.not_ge (hh n)

theorem row_bounds {z : I → ℝ} (hz : ∀ i, 0 < z i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, G.step t z i / z i ∈ Set.Icc a b) :
    G.radius t ∈ Set.Icc a b :=
  ⟨G.lower hz ha (fun i => (le_div_iff₀ (hz i)).mp (h i).1),
    G.radius_le (G.upper hz hb (fun i => (div_le_iff₀ (hz i)).mp (h i).2))⟩

theorem above_radius (h : G.radius t < a) : a ∈ G.bounds t := by
  obtain ⟨b,⟨hb,C,hC,he⟩,hba⟩ := exists_lt_of_csInf_lt (G.inhabited_bounds t) h
  exact ⟨hb.trans hba.le,C,hC,fun n i => (he n i).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba.le n) hC.le)⟩

end
end RenewalQEC.Distance.Surface.Line.Grid.Graph
