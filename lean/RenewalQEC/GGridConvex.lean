import RenewalQEC.GGridBlend

/-! # G.4. Log convexity of grid growth with fixed normalization -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Graph
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
variable {v w q r t u a b c : ℝ}
variable (G : Graph I J)

theorem radius_blend (h : G.LogAffine) (ht : t ∈ rangeT) (hu : u ∈ rangeT) (ha : a ∈ rangeT) :
    G.radius (a*t+(1-a)*u) ≤ Surface.weight a (G.radius t) (G.radius u) := by
  have hl : Tendsto (fun x => Surface.weight a (G.radius t+x) (G.radius u+x)) (𝓝[>] 0)
      (𝓝 (Surface.weight a (G.radius t) (G.radius u))) := by
    have hh : Continuous (fun x => Surface.weight a (G.radius t+x) (G.radius u+x)) :=
      ((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr ha.1)).mul
        ((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr (sub_nonneg.mpr ha.2)))
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact G.radius_le (G.bounds_blend h ht hu ha (G.above_radius (lt_add_of_pos_right _ hx))
    (G.above_radius (lt_add_of_pos_right _ hx)))

def normalizedRate (b c t : ℝ) := G.radius t / Surface.weight t b c

theorem weight_shift (hb : 0 < b) (hc : 0 < c) (a t u : ℝ) (ha : a ∈ rangeT) :
    Surface.weight (a*t+(1-a)*u) b c =
    Surface.weight a (Surface.weight t b c) (Surface.weight u b c) := by
  simpa only [commonWeight,if_pos (And.intro hb hc)] using
    (blend (x := b) (y := c) (u := u) (t := t) ha)

theorem positive_weight (hb : 0 < b) (hc : 0 < c) (t : ℝ) : 0 < Surface.weight t b c :=
  mul_pos (rpow_pos_of_pos hb _) (rpow_pos_of_pos hc _)

theorem norm_blend (h : G.LogAffine) (ht : t ∈ rangeT) (hu : u ∈ rangeT) (ha : a ∈ rangeT)
    (hb : 0 < b) (hc : 0 < c) :
    G.normalizedRate b c (a*t+(1-a)*u) ≤
      Surface.weight a (G.normalizedRate b c t) (G.normalizedRate b c u) := by
  refine (div_le_div_of_nonneg_right (G.radius_blend h ht hu ha)
    (positive_weight hb hc (a*t+(1-a)*u)).le).trans_eq ?_
  rw [weight_shift hb hc a t u ha,normalizedRate,normalizedRate]
  unfold Surface.weight
  erw [div_rpow (G.nonnegative _) (positive_weight hb hc t).le,
    div_rpow (G.nonnegative _) (positive_weight hb hc u).le,div_mul_div_comm]
  rfl

theorem convex (h : G.LogAffine) (hb : 0 < b) (hc : 0 < c) :
    ConvexOn ℝ rangeT (G.normalizedRate b c) := by
  have hn (x : ℝ) : 0 ≤ G.normalizedRate b c x :=
    div_nonneg (G.nonnegative x) (positive_weight hb hc x).le
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy i j hi hj he
  have hz : i ∈ rangeT := ⟨hi,by linarith⟩
  rw [show j = 1-i by linarith]
  exact (G.norm_blend h hx hy hz hb hc).trans (between hz (hn x) (hn y)).2

end
end RenewalQEC.Distance.Surface.Line.Grid.Graph
