import RenewalQEC.GLineRows

/-! # G.4. Joint continuity of the line pressure along continuous parameter families -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


variable {X : Type} [TopologicalSpace X] {Q R T : X → ℝ} {a : ℝ}

theorem F_continuous (v : ℝ) (hq : Continuous Q) (hr : Continuous R) (z : Word n) :
    Continuous (fun x => F v (Q x) (R x) z) := by
  unfold F weight siteFactor
  refine continuous_finsetSum _ fun h _ => continuous_finsetProd _ fun i _ => ?_
  refine Continuous.mul (by unfold measured; fun_prop) ?_
  by_cases hi : i.val = 0
  · simp only [emission,hi,↓reduceDIte]
    exact continuous_const
  simp only [emission,hi,↓reduceDIte,edge]
  refine continuous_finsetProd _ fun j _ => ?_
  unfold bern
  split <;> fun_prop

theorem atSize_continuous (hq : Continuous Q) (hr : Continuous R) (ht : Continuous T)
    (hv : ∀ x, Valid v (Q x) (R x)) (hw : ∀ x, Valid w (Q x) (R x)) (n : ℕ) :
    Continuous (fun x => atSize n v w (Q x) (R x) (T x)) := by
  refine Continuous.div_const (Continuous.log ?_ (fun x => (H_pos (hv x) (hw x) _ _).ne')) _
  unfold H
  refine continuous_finsetSum _ fun z _ => Continuous.mul ?_ ?_
  · exact (F_continuous v hq hr z).rpow ht (fun x => Or.inl (F_pos (hv x) z).ne')
  · exact (F_continuous w hq hr (flip z)).rpow (continuous_const.sub ht)
      (fun x => Or.inl (F_pos (hw x) _).ne')

omit [TopologicalSpace X] in
theorem family_uniform (ha : 0 < a) (hl : ∀ x, a ≤ Q x) (ht : ∀ x, T x ∈ rangeT)
    (hv : ∀ x, Valid v (Q x) (R x)) (hw : ∀ x, Valid w (Q x) (R x)) :
    TendstoUniformly (fun n x => atSize n v w (Q x) (R x) (T x))
      (fun x => slope v w (Q x) (R x) (T x)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x := log (4*a^2))).div_atTop hd
  have h2 := (tendsto_const_nhds (x := log 4)).div_atTop hd
  filter_upwards [h1.eventually_const_lt (neg_lt_zero.mpr he),h2.eventually_lt_const he,
    eventually_gt_atTop 0] with n hn hm hp
  intro x
  obtain ⟨h3,h4⟩ := (slope_limit (hv x) (hw x) (ht x)).2 n hp
  have hx := (hv x).early
  have hn' := hn.trans_le (div_le_div_of_nonneg_right
    (log_le_log (by positivity : 0 < 4*a^2) (show 4*a^2 ≤ 4*Q x^2 by nlinarith [hl x]))
    (Nat.cast_nonneg n))
  have h0 : 0 < 1-Q x := by linarith [hx.2]
  have hm' := lt_of_le_of_lt (div_le_div_of_nonneg_right
    (log_le_log (by positivity : 0 < 4*(1-Q x)^2) (show 4*(1-Q x)^2 ≤ 4 by
      nlinarith [hx.1,hx.2])) (Nat.cast_nonneg n)) hm
  rw [add_div] at h3 h4
  rw [Real.dist_eq,abs_lt]
  unfold atSize
  constructor <;> linarith

theorem family_continuous (ha : 0 < a) (hl : ∀ x, a ≤ Q x)
    (hq : Continuous Q) (hr : Continuous R) (ht : Continuous T) (hi : ∀ x, T x ∈ rangeT)
    (hv : ∀ x, Valid v (Q x) (R x)) (hw : ∀ x, Valid w (Q x) (R x)) :
    Continuous (fun x => slope v w (Q x) (R x) (T x)) :=
  (family_uniform ha hl hi hv hw).continuous
    (Eventually.of_forall (atSize_continuous hq hr ht hv hw)).frequently

end
end RenewalQEC.Distance.Surface.Line
