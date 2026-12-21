import RenewalQEC.MethodsDeviance

/-! # B.2. Fitted probabilities are within O(t) of the true law -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


def full (P : Table) := (∀ y, 0 < P y) ∧ (∀ y, P y ≤ 2)

theorem full_cells {a : Param} (ha : ∀ y, 0 < cells a y) : full (cells a) := by
  refine ⟨ha, fun y => ?_⟩
  have h := Finset.single_le_sum (fun z _ => (ha z).le) (Finset.mem_univ y)
  rw [normalized] at h
  exact h.trans (by norm_num)

theorem full_near (b : Bool) : ∀ᶠ P in 𝓝 (cells (center b)), full P := by
  have h (y : Record) := (continuous_apply (A := fun _ : Record => ℝ) y).tendsto (cells (center b))
  have hl : ∀ᶠ P in 𝓝 (cells (center b)), ∀ y, 0 < P y :=
    eventually_all.mpr fun y => (h y).eventually_const_lt (positive b y)
  have hu : ∀ᶠ P in 𝓝 (cells (center b)), ∀ y, P y < 2 := by
    refine eventually_all.mpr fun y => (h y).eventually_lt_const ?_
    have hh := Finset.single_le_sum (fun z _ => (positive b z).le) (Finset.mem_univ y)
    rw [normalized] at hh
    exact hh.trans_lt (by norm_num)
  exact (hl.and hu).mono fun _ hh => ⟨hh.1,fun y => (hh.2 y).le⟩

theorem full_frequencies (b : Bool) (M : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Table, ‖w‖ ≤ M → full (frequencies b s w) := by
  have h := on_compact (isCompact_closedBall (0:Table) M)
    (fun s w => full (frequencies b s w)) (by
      intro w _
      have ht : Tendsto (fun z : ℝ × Table => frequencies b z.1 z.2)
          ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 w) (𝓝 (cells (center b) + (0:ℝ) • w)) :=
        tendsto_const_nhds.add ((tendsto_fst.mono_right nhdsWithin_le_nhds).smul tendsto_snd)
      rw [zero_smul,add_zero] at ht
      exact ht.eventually (full_near b))
  simpa only [Metric.mem_closedBall,dist_zero_right] using h

def budget (b : Bool) (M : ℝ) := ∑ y, M^2 / cells (center b) y

theorem div_bound (b : Bool) {s M : ℝ} {w : Table} (hs : 0 < s) (hw : ‖w‖ ≤ M)
    (hp : full (frequencies b s w)) :
    divergence (frequencies b s w) (cells (center b)) ≤ s^2 * budget b M := by
  unfold budget divergence
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => (dev_upper (hp.1 y) (positive b y)).trans ?_
  simp only [frequencies,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,
    mul_pow,← mul_div_assoc]
  have ht := (norm_le_pi_norm w y).trans hw
  rw [Real.norm_eq_abs] at ht
  have hq := positive b y
  rw [← sq_abs (w y)]
  gcongr

theorem table_bound (b : Bool) {s M : ℝ} {w : Table} (hs : 0 < s) (hw : ‖w‖ ≤ M)
    (hp : full (frequencies b s w)) {a : Param} (ha : ∀ y, 0 < cells a y)
    (hf : contrast b (frequencies b s w) a ≤ 0) :
    ‖cells a - cells (center b)‖ ≤ s * (√(8*budget b M) + M) := by
  let P := frequencies b s w
  have hb : divergence P (cells a) ≤ s^2 * budget b M := by
    rw [← dev_contrast b hp.1 ha] at hf
    exact (show divergence P (cells a) ≤ divergence P (cells (center b)) by
      linarith only [hf]).trans (div_bound b hs hw hp)
  have h : ‖P - cells a‖ ≤ s * √(8*budget b M) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ s * √(8*budget b M))]
    intro y
    have hl (z) := dev_lower (hp.1 z) (ha z) (hp.2 z) ((full_cells ha).2 z)
    have hu : (P y - cells a y)^2 ≤ s^2 * (8*budget b M) := by
      have hd : dev (P y) (cells a y) ≤ divergence P (cells a) :=
        Finset.single_le_sum (f := fun z => dev (P z) (cells a z)) (fun z _ => by nlinarith only [hl z,sq_nonneg (P z - cells a z)])
          (Finset.mem_univ y)
      linarith only [hl y,hd,hb]
    rw [Pi.sub_apply,Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hu).trans (by rw [Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hs.le])
  have he : P - cells (center b) = s • w := by simp [P,frequencies]
  rw [norm_sub_rev] at h
  rw [mul_add]
  have ht := dist_triangle (cells a) P (cells (center b))
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add h (by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hs]; gcongr))

end Fit
end
end RenewalQEC.Methods
