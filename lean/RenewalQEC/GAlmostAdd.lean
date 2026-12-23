import RenewalQEC.GPhysicalRates
import Mathlib.Analysis.Subadditive

/-! # G.4. A finite-block error bar from upper and lower additive defects -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

variable {f : ℕ → ℝ} {a b : ℝ}

theorem linear_majorant (h : Subadditive f) (k : ℕ) (hk : 0 < k) :
    f k ≤ (k:ℝ)*f 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hh := h k 1
    push_cast
    linarith

theorem bounded_quotient {g : ℕ → ℝ} (hg : Subadditive g)
    (h : ∀ n, 0 ≤ f n + g n) : BddBelow (Set.range fun n => f n/(n:ℝ)) := by
  refine ⟨min 0 (-g 1),?_⟩
  rintro _ ⟨k,rfl⟩
  by_cases hk : k = 0
  · simp [hk]
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  refine (min_le_right _ _).trans ((le_div_iff₀ hp).mpr ?_)
  linarith [linear_majorant hg k (Nat.pos_of_ne_zero hk),h k]

theorem defect_limit (hab : a ≤ b)
    (h : ∀ n k, f (n+k) ∈ Set.Icc (f n+f k+a) (f n+f k+b)) :
    ∃ L : ℝ, Tendsto (fun n => f n/(n:ℝ)) atTop (𝓝 L) ∧
      ∀ k : ℕ, 0 < k → L ∈ Set.Icc ((f k+a)/k) ((f k+b)/k) := by
  let u := fun n => f n+b
  let v := fun n => -(f n+a)
  have hu : Subadditive u := by intro n k; unfold u; linarith [(h n k).2]
  have hv : Subadditive v := by intro n k; unfold v; linarith [(h n k).1]
  have hb := bounded_quotient (f := u) hv (by intro n; unfold u v; linarith)
  have ha := bounded_quotient (f := v) hu (by intro n; unfold u v; linarith)
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => f n/(n:ℝ)) atTop (𝓝 hu.lim) := by
    have hl := (hu.tendsto_lim hb).sub ((tendsto_const_nhds (x := b)).div_atTop hd)
    rw [sub_zero] at hl
    exact hl.congr (fun n => by unfold u; ring)
  have he : hv.lim = -hu.lim := by
    have hl := (ht.add ((tendsto_const_nhds (x := a)).div_atTop hd)).neg
    rw [add_zero] at hl
    exact tendsto_nhds_unique (hv.tendsto_lim ha) (hl.congr (fun n => by unfold v; ring))
  refine ⟨_,ht,fun k hk => ⟨?_,hu.lim_le_div hb hk.ne'⟩⟩
  have hi := hv.lim_le_div ha hk.ne'
  rw [he] at hi
  unfold v at hi
  rw [neg_div] at hi
  exact neg_le_neg_iff.mp hi

end
end RenewalQEC.Distance.Surface.Line
