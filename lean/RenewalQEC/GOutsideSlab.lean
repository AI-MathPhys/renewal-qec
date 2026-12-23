import RenewalQEC.GLocalDecision

/-! # G.2. Off the local neighborhood, a score slab costs an exponential factor -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}


def radius (e : ℝ) := e*gapSize/8

theorem outside (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t : Bool)
    (z : Words d) (hd : 0 < d) (hs : 4*factor p e*|x| ≤ radius e)
    (ho : (d:ℝ)*(e*gapSize/4) < fluct (P.sym t) z) :
    radius e*√(d:ℝ) < fluct (P.nu Q t) z/√(d:ℝ) := by
  have ht := (fluct_center (P.sym t) (P.nu Q t) z).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ((l1_change h k hn t).trans hs)
      (Nat.cast_nonneg _)) _)
  rw [lt_div_iff₀ (by positivity),mul_assoc,Real.mul_self_sqrt (by positivity)]
  unfold radius at *
  linarith only [ht,ho]

theorem score_eq (P : Law K m p) (t : Bool) (z : Words d) :
    total (P.contrast t) z = 2*log (wt (P.oddsRoot t) z) := by
  rw [total,wt,log_prod (fun i _ => (P.root_pos t (z i)).ne'),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Law.oddsRoot,log_div (sqrt_pos.mpr (P.entry_pos _)).ne'
    (sqrt_pos.mpr (P.entry_pos _)).ne',log_sqrt (P.entry_pos _).le,log_sqrt (P.entry_pos _).le]
  simp only [Law.contrast,Law.alt,Law.atoms,Function.comp_apply]
  ring

open scoped Classical in
theorem outside_cost (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t : Bool)
    (d : ℕ) (hd : 0 < d) (hs : 4*factor p e*|x| ≤ radius e) (b : ℝ) :
    (∑ z : Words d, if total (Q.contrast t) z ∈ Set.Icc b (b+1) ∧
      (d:ℝ)*(e*gapSize/4) < fluct (P.sym t) z then wt (P.nu Q t) z else 0) ≤
    (64*exp 2*P.tiltSum Q/e^2)/√(d:ℝ) * exp (-((radius e)^2/1024*d)) := by
  have he := h.eps
  have hp : 0 < radius e := by unfold radius; have := gap_pos; positivity
  have hh := P.slab_tail Q t (pow_pos he 2) (h.reserve k).1 (h.reserve k).2 k.sep
    d hd b (radius e*√(d:ℝ)) (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),mul_div_right_comm ((radius e)^2)] at hh
  refine le_trans ?_ hh
  unfold Slab.mass
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i hz
    have hy : Slab.event (P.nu Q t) (Q.oddsRoot t) b (radius e*√(d:ℝ)) z :=
      ⟨(score_eq Q t z) ▸ hz.1,outside h k hn t z hd hs hz.2⟩
    rw [if_pos hy]
  · split
    · exact wt_nonneg (fun i => div_nonneg (P.tilted_pos Q t i).le (P.tilt_pos Q).le) _
    · exact le_rfl

end
end RenewalQEC.Distance.SuppG.Margin
