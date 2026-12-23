import RenewalQEC.GWeightedTilt

/-! # G.5. Attainment and convergence of the normalized minimum Z -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {p v w q r t : ℝ}

def least (f : ℝ → ℝ) := sInf (f '' rangeT)
def Z (m : ℕ) (p v w q r : ℝ) := least (zRatio m p v w q r)
def gamma (p v w q r : ℝ) := least (gammaObj p v w q r)

theorem least_eq {f : ℝ → ℝ} (ht : t ∈ rangeT) (hm : IsMinOn f rangeT t) :
    least f = f t :=
  IsLeast.csInf_eq ⟨Set.mem_image_of_mem f ht,by rintro _ ⟨x,hx,rfl⟩; exact hm hx⟩

theorem Z_at (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ) (ht : t ∈ rangeT) (hm : IsMinOn (zObj m p v w q r) rangeT t) :
    Z m p v w q r = zRatio m p v w q r t := by
  refine least_eq ht ?_
  intro u hu
  have hd : 0 < (side m:ℝ) := by unfold side; positivity
  have ha : zObj m p v w q r t ≤ zObj m p v w q r u := hm hu
  obtain ⟨hp,he⟩ := z_identity h hw m ht
  obtain ⟨hp',he'⟩ := z_identity h hw m hu
  rw [← he,← he',div_le_div_iff_of_pos_right hd] at ha
  exact (log_le_log_iff hp hp').mp ha

theorem gamma_at (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ u ∈ rangeT, IsMinOn (gammaObj p v w q r) rangeT u ∧
      gamma p v w q r = gammaObj p v w q r u := by
  obtain ⟨u,hu,hm⟩ := minimum_exists
    (show ContinuousOn (gammaObj p v w q r) rangeT from
      normalized_cont (ceiling_cont h hw hq hh hr) _ _)
  exact ⟨u,hu,hm,least_eq hu hm⟩

theorem Z_limit (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    (∀ m, 0 < Z m p v w q r) ∧
    Tendsto (fun m => log (Z m p v w q r)/(side m:ℝ)) atTop (𝓝 (gamma p v w q r)) := by
  obtain ⟨t,ht,hm,he⟩ := gamma_at h hw hq hh hr
  have hc (m : ℕ) : ContinuousOn (zObj m p v w q r) rangeT :=
    normalized_cont (logTilt_cont h hw hq m) _ _
  choose u hu ho using fun m => minimum_exists (hc m)
  constructor
  · intro m
    rw [Z_at h hw m (hu m) (ho m)]
    exact (z_identity h hw m (hu m)).1
  rw [he]
  refine (min_limit (z_uniform h hw hq hh hr) ht hm hu ho).congr (fun m => ?_)
  rw [Z_at h hw m (hu m) (ho m)]
  exact (z_identity h hw m (hu m)).2.symm

end
end RenewalQEC.Distance.Surface.Square
