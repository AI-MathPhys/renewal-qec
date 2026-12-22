import RenewalQEC.GSquare

/-! # G.5. Common support of the measured words -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {p r v w : ℝ}

def valid (p v : ℝ) := 0 < p ∧ 0 < 1-2*p-p*(1-v) ∧ v ∈ Set.Ioo (0:ℝ) 1

theorem valid_center (hv : v ∈ Set.Ioo (0:ℝ) 1) : valid 0.03 v :=
  ⟨by norm_num,by linarith [hv.1],hv⟩

theorem valid_bulk (hp : 0 < p) (h : 2.97*p < 1) : valid p 0.03 :=
  ⟨hp,by linarith,by constructor <;> norm_num⟩

theorem source_nonneg (h : valid p v) (z : Site 2) : 0 ≤ source 2 p v z := by
  unfold source renewal
  push_cast
  exact site_nn h.2.1.le (mul_nonneg h.1.le (sub_nonneg.mpr h.2.2.2.le))
    (mul_nonneg h.1.le h.2.2.1.le) h.1.le z

theorem measured_nonneg (h : valid p v) (hr : r ∈ Set.Ioo (0:ℝ) 1) (z : Site 2) :
    0 ≤ measured p v r z :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) (source_nonneg h z))
    (mul_nonneg hr.1.le (source_nonneg h _))

def allowed (u : Mask 2) := (u = flat 2 false ∨ u = flat 2 true) ∨ interior u

theorem terminal_pos (h : valid p v) {u : Mask 2} (hu : allowed u) :
    0 < source 2 p v (u,true) := by
  simp only [source,renewal,site,ite_true,single]
  by_cases h' : u = flat 2 false ∨ u = flat 2 true
  · rw [if_pos h']; exact mul_pos h.1 (sub_pos.mpr h.2.2.2)
  rw [if_neg h',if_pos (hu.resolve_left h')]
  exact h.1

theorem measured_support (h : valid p v) (hr : r ∈ Set.Ioo (0:ℝ) 1) (z : Site 2) :
    0 < measured p v r z ↔ allowed z.1 := by
  obtain ⟨u,b⟩ := z
  change _ ↔ allowed u
  by_cases hu : allowed u
  · have hp := terminal_pos h hu
    have hn := source_nonneg h (u,false)
    refine iff_of_true ?_ hu
    cases b
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2.le) hn)
        (mul_pos hr.1 hp)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr.2) hp) (mul_nonneg hr.1.le hn)
  · have h1 : u ≠ flat 2 false := fun e => hu (.inl (.inl e))
    have h2 : u ≠ flat 2 true := fun e => hu (.inl (.inr e))
    have h3 : ¬ interior u := fun e => hu (.inr e)
    cases b <;> simp [hu,measured,source,renewal,site,single,h1,h2,h3]

def ratioCost (v w r : ℝ) :=
  ∑ z : Site 2, measured 0.03 v r z / measured 0.03 w r (swapLast z)

theorem ratio_nonneg (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ ratioCost v w r :=
  sum_nonneg fun _ _ => div_nonneg (measured_nonneg (valid_center hv) hr _)
    (measured_nonneg (valid_center hw) hr _)

theorem site_ratio (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) {C : ℝ} (hc : ratioCost v w r ≤ C) (z : Site 2) :
    measured 0.03 v r z ≤ exp C * measured 0.03 w r (swapLast z) := by
  have hn := measured_nonneg (valid_center hw) hr (swapLast z)
  by_cases h : 0 < measured 0.03 v r z
  · have hp := (measured_support (valid_center hw) hr (swapLast z)).mpr
      ((measured_support (valid_center hv) hr z).mp h)
    rw [← div_le_iff₀ hp]
    refine le_trans ?_ (hc.trans (by linarith [add_one_le_exp C]))
    exact single_le_sum (f := fun u => measured 0.03 v r u / measured 0.03 w r (swapLast u))
      (fun _ _ => div_nonneg (measured_nonneg (valid_center hv) hr _)
        (measured_nonneg (valid_center hw) hr _)) (mem_univ z)
  exact (le_of_not_gt h).trans (mul_nonneg (exp_pos _).le hn)

end
end RenewalQEC.Distance.Surface.Square
