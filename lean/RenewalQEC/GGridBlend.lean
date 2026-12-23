import RenewalQEC.GGridTest

/-! # G.4. A fixed lower interpolation grid gives log-convex path sums -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Graph
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
variable {v w q r t u a b c : ℝ}
variable (G : Graph I J)

def LogAffine : Prop := ∀ t ∈ rangeT, ∀ u ∈ rangeT, ∀ a ∈ rangeT, ∀ i j,
  G.coeff (a*t+(1-a)*u) i j = Surface.weight a (G.coeff t i j) (G.coeff u i j)

omit [Fintype I] [Nonempty I] [Fintype J] in
theorem affine_coeff {d x y : I → J → ℝ} (hd : ∀ i j, 0 ≤ d i j)
    (he : ∀ t ∈ rangeT, ∀ i j, G.coeff t i j = d i j*commonWeight t (x i j) (y i j)) :
    G.LogAffine := by
  intro t ht u hu a ha i j
  have hz : a*t+(1-a)*u ∈ rangeT := by
    have hh := convex_Icc (0:ℝ) 1 ht hu ha.1 (sub_nonneg.mpr ha.2) (by ring)
    simpa only [smul_eq_mul] using hh
  rw [he _ hz,he _ ht,he _ hu,blend ha,
    Match.scale_weight ha (hd _ _) (common_nonneg _ _ _) (common_nonneg _ _ _)]

theorem merge {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    Surface.weight a (x*z) (y*w) = Surface.weight a x y * Surface.weight a z w := by
  rw [Surface.weight,Surface.weight,Surface.weight,mul_rpow hx hz,mul_rpow hy hw]
  ring

omit [Fintype I] [Nonempty I] in
theorem walk_blend (h : G.LogAffine) (ht : t ∈ rangeT) (hu : u ∈ rangeT) (ha : a ∈ rangeT)
    (n : ℕ) (i : I) : G.walk (a*t+(1-a)*u) n i ≤
    Surface.weight a (G.walk t n i) (G.walk u n i) := by
  induction n generalizing i with
  | zero => simp [walk,Surface.weight]
  | succ n ih =>
    rw [walk,walk,walk]
    unfold step
    refine le_trans ?_ (holder ha
      (fun j => mul_nonneg (G.nn t i j) (G.walk_nn t n (G.next i j)))
      (fun j => mul_nonneg (G.nn u i j) (G.walk_nn u n (G.next i j))))
    refine sum_le_sum fun j _ => ?_
    change _ ≤ Surface.weight a _ _
    rw [merge (G.nn _ _ _) (G.nn _ _ _) (G.walk_nn _ _ _) (G.walk_nn _ _ _),
      ← h t ht u hu a ha]
    exact mul_le_mul_of_nonneg_left (ih _) (G.nn _ _ _)

omit [Fintype I] [Nonempty I] in
theorem bounds_blend (h : G.LogAffine) (ht : t ∈ rangeT) (hu : u ∈ rangeT) (ha : a ∈ rangeT)
    (hb : b ∈ G.bounds t) (hc : c ∈ G.bounds u) :
    Surface.weight a b c ∈ G.bounds (a*t+(1-a)*u) := by
  obtain ⟨hb,C,hC,hx⟩ := hb
  obtain ⟨hc,D,hD,hy⟩ := hc
  have he (n : ℕ) : Surface.weight a (b^n) (c^n) = Surface.weight a b c ^ n := by
    induction n with
    | zero => simp [Surface.weight]
    | succ n ih =>
      rw [pow_succ,pow_succ c,pow_succ,merge (pow_nonneg hb _) (pow_nonneg hc _) hb hc,ih]
  refine ⟨(le_min hb hc).trans (between ha hb hc).1,Surface.weight a C D,
    (lt_min hC hD).trans_le (between ha hC.le hD.le).1,fun n i => ?_⟩
  refine (G.walk_blend h ht hu ha n i).trans ((power_mono
    (G.walk_nn _ _ _) (G.walk_nn _ _ _) (hx n i) (hy n i) ha).trans_eq ?_)
  rw [merge hC.le hD.le (pow_nonneg hb _) (pow_nonneg hc _),he]

end
end RenewalQEC.Distance.Surface.Line.Grid.Graph
