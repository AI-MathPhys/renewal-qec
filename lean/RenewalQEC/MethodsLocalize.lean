import RenewalQEC.MethodsTableBound

/-! # B.2. Localization of *all* likelihood competitors

The estimator is not assumed consistent. Any admissible fit doing at
least as well as the truth has root-N bounded parameter error whenever
the empirical table has root-N bounded error.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


def admissible (a : Param) := a ∈ feasible ∧ ∀ y, 0 < cells a y

def optimal (b : Bool) (P : Table) (a : Param) :=
  admissible a ∧ ∀ z, admissible z → contrast b P a ≤ contrast b P z

theorem center_ok (b : Bool) : admissible (center b) :=
  ⟨(neighborhood b).self_of_nhds.mpr (show (0:ℝ) ≤ 0 from le_rfl),positive b⟩

theorem at_center (b : Bool) (P : Table) : contrast b P (center b) = 0 := by
  simp [contrast,fun y => div_self (positive b y).ne']

theorem near_ok (b : Bool) : ∀ᶠ a in 𝓝 (center b), (a ∈ feasible ↔ a ∈ half) ∧
    ∀ y, 0 < cells a y :=
  (neighborhood b).and (eventually_all.mpr fun y =>
    ((smooth_cell y).continuous.tendsto _).eventually_const_lt (positive b y))

theorem inside {a : Param} (ha : a ∈ feasible) : box a :=
  ⟨ha.1,ha.2.1,(ha.2.2.1 3 (by simp)).2,(ha.2.2.1 4 (by simp)).2⟩

theorem localization (b : Bool) (M : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Table, ‖w‖ ≤ M → ∀ a, admissible a →
      contrast b (frequencies b s w) a ≤ 0 → ‖a - center b‖ ≤ s*C := by
  have hx := (open_box b).self_of_nhds
  obtain ⟨L,hL,ho⟩ := (smooth_inverse hx).isBigO_sub.exists_pos
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ho.bound
  let D := √(8*budget b M) + M
  refine ⟨L * D, ?_⟩
  have h : Tendsto (fun s : ℝ => s*D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Set.Ioi 0))).mul_const D
  filter_upwards [full_frequencies b M,self_mem_nhdsWithin,h.eventually_lt_const hδ]
    with s hf hs hd'
  intro w hw a ha hfit
  have ht := table_bound b hs hw (hf w hw) ha.2 hfit
  have hl := hd (show cells a ∈ Metric.ball (cells (center b)) δ by
    rw [Metric.mem_ball,dist_eq_norm]; exact ht.trans_lt hd')
  change ‖inverse (cells a) - inverse (cells (center b))‖ ≤ L*‖cells a - cells (center b)‖ at hl
  rw [recover (inside ha.1),recover hx] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left ht hL.le).trans (by unfold D; linarith))

def scaled (b : Bool) (s : ℝ) (a : Param) := s⁻¹ • (a - center b)

theorem unscale (b : Bool) {s : ℝ} (hs : 0 < s) (a : Param) :
    center b + s • scaled b s a = a := by
  rw [scaled,smul_inv_smul₀ hs.ne',add_sub_cancel]

theorem bounded (b : Bool) (M : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Table, ‖w‖ ≤ M → ∀ a, admissible a →
      contrast b (frequencies b s w) a ≤ 0 → scaled b s a ∈ Metric.closedBall 0 C := by
  obtain ⟨C,hC⟩ := localization b M
  refine ⟨C,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin] with s h hs
  intro w hw a ha hf
  change 0 < s at hs
  rw [Metric.mem_closedBall,dist_zero_right,scaled,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs]
  exact h w hw a ha hf

end Fit
end
end RenewalQEC.Methods
