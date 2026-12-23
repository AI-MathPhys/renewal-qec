import RenewalQEC.GTiltLimit

/-! # G.5. Uniform convergence on the closed tilt interval -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology SuppG
variable {p v w q r : ℝ}

theorem tilt_uniform {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hl : ∀ n, ∀ x ∈ rangeT, ∀ y ∈ rangeT, |F n x-F n y| ≤ C*|x-y|)
    (hf : ∀ x ∈ rangeT, ∀ y ∈ rangeT, |f x-f y| ≤ C*|x-y|)
    (hp : ∀ x ∈ rangeT, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop rangeT := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hd : 0 < ε/(3*(C+1)) := by positivity
  obtain ⟨S,hs,hfin,hcover⟩ := finite_cover_balls_of_compact
    (show IsCompact rangeT from isCompact_Icc) hd
  have he : ∀ᶠ n in atTop, ∀ x ∈ S, |F n x-f x| < ε/3 := by
    refine (eventually_all_finite hfin).mpr fun x hx => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hp x (hs hx)) (ε/3) (by positivity)
  filter_upwards [he] with n hn
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
  rw [Metric.mem_ball,Real.dist_eq,lt_div_iff₀ (by positivity)] at hxy
  have hm := abs_lt.mp (hn y hy)
  have h1 := abs_le.mp (hl n x hx y (hs hy))
  have h2 := abs_le.mp (hf x hx y (hs hy))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [abs_nonneg (x-y)]

theorem physical_uniform (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    TendstoUniformlyOn (fun m t => normLog m p v w r t q)
      (ceiling p v w q r) atTop (Set.Icc (0:ℝ) 1) :=
  tilt_uniform (C := bound v w r) ((ratio_nonneg h.recur hw h.late).trans (le_max_left _ _))
    (fun m _ ht _ hu => tilt_lip h hw hq m ht hu)
    (fun _ ht _ hu => ceiling_lip h hw hq hh hr ht hu)
    (fun _ ht => physical_P4 h hw hq hh hr ht)

theorem min_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ} {u : ℕ → ℝ}
    (h : TendstoUniformlyOn F f atTop rangeT) (ht : t ∈ rangeT) (hm : IsMinOn f rangeT t)
    (hu : ∀ n, u n ∈ rangeT) (ho : ∀ n, IsMinOn (F n) rangeT (u n)) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 (f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn
  have h1 := hn t ht
  have h2 := hn (u n) (hu n)
  rw [Real.dist_eq,abs_lt] at h1 h2 ⊢
  change -ε < F n (u n)-f t ∧ F n (u n)-f t < ε
  have h3 : f t ≤ f (u n) := hm (hu n)
  have h4 : F n (u n) ≤ F n t := ho n ht
  constructor <;> linarith

end
end RenewalQEC.Distance.Surface.Square
