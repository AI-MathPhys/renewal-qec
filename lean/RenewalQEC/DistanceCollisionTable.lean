import RenewalQEC.DistanceCollisionGrid

/-! # A.7. Individual losing-class limits, including all three slopes -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau

theorem class_limits (c : ℝ) {t : Code} {d : Bool} {k m n : ℕ}
    (h : checkClass t d k m n) :
    Tendsto (fun p => A c p (obsOf t) d) (𝓝[>] 0) (𝓝 ((m:ℝ)/64 * c^k)) ∧
    Tendsto (fun p => B c p (obsOf t) d) (𝓝[>] 0) (𝓝 ((n:ℝ)/64 * c^k)) := by
  simp only [checkClass,decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact ⟨monomial_row c (v := fun p => p) (by decide) (by simpa using hp) h1 h2,
    monomial_row c (v := fun _ => 3/4) (by decide) (by norm_num) h3 h4⟩

def coeffA (c : ℝ) : Family → ℝ
  | .third => min 1 (2*c)
  | _ => min 1 c

def coeffB (c : ℝ) : Family → ℝ
  | .first => min (1/4) c
  | .second => min (1/4) (c/4)
  | .third => min (1/4) (5*c/4)

def losing (P : ℝ → Obs → Bool → ℝ) (t : Code) (p : ℝ) :=
  min (P p (obsOf t) false) (P p (obsOf t) true)

theorem smaller {P : ℝ → Obs → Bool → ℝ} {t : Code} {d : Bool} {x y : ℝ}
    (h : Tendsto (fun p => P p (obsOf t) d) (𝓝[>] 0) (𝓝 x))
    (g : Tendsto (fun p => P p (obsOf t) (!d)) (𝓝[>] 0) (𝓝 y)) :
    Tendsto (losing P t) (𝓝[>] 0) (𝓝 (min x y)) := by
  cases d
  · exact h.min g
  · exact (h.min g).congr fun _ => min_comm _ _

theorem collision_table (c : ℝ) {t : Code} {f : Family} (hf : family t = some f) :
    Tendsto (losing (A c) t) (𝓝[>] 0) (𝓝 (coeffA c f)) ∧
    Tendsto (losing (B c) t) (𝓝[>] 0) (𝓝 (coeffB c f)) := by
  obtain ⟨d,h,g⟩ := both_classes hf
  obtain ⟨ha,hb⟩ := class_limits c h
  obtain ⟨ga,gb⟩ := class_limits c g
  have ea : coeffA c f = min ((64:ℝ)/64*c^0) ((slopeA f:ℝ)/64*c^1) := by
    cases f <;> norm_num [coeffA,slopeA]
  have eb : coeffB c f = min ((16:ℝ)/64*c^0) ((slopeB f:ℝ)/64*c^1) := by
    cases f <;> norm_num [coeffB,slopeB] <;> congr 1 <;> ring
  rw [ea,eb]
  exact ⟨smaller ha ga,smaller hb gb⟩

/-- Family I also causes strict leading disagreements below the plateau. -/
theorem first_reversal {c : ℝ} (hl : 1/4 < c) (hu : c < 1) {t : Code}
    (hf : family t = some .first) :
    ∃ d, ∀ᶠ p in 𝓝[>] (0:ℝ), A c p (obsOf t) (!d) < A c p (obsOf t) d ∧
      B c p (obsOf t) d < B c p (obsOf t) (!d) := by
  obtain ⟨d,h,g⟩ := both_classes hf
  obtain ⟨ha,hb⟩ := class_limits c h
  obtain ⟨ga,gb⟩ := class_limits c g
  exact ⟨d,(ga.eventually_lt ha (by norm_num [slopeA]; linarith)).and
    (hb.eventually_lt gb (by norm_num [slopeB]; linarith))⟩

end Plateau
end
end RenewalQEC.Distance
