import RenewalQEC.GCoordinates

/-! # G.3. Unrounded coordinate bounds for the two-record argument -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real

variable {v w : ℝ}


def coefA := 1 / √(0.91:ℝ)
def coefB := 1 / √(0.027:ℝ)

theorem exact_curve {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |curve x-curve y| ≤ coefA*|x-y| := by
  refine logs (g := fun z => 1/√(0.91+z^2)) hx hy ?_ ?_
  · intro z hz
    have hh : 0 < 0.91+z^2 := by positivity
    have hd := ((((hasDerivAt_id' z).pow 2).const_add 0.91).sqrt hh.ne').add (hasDerivAt_id' z)
    have h1 : 0 < √(0.91+z^2)+z := by positivity
    convert hd.log h1.ne' using 1
    dsimp
    field_simp
    ring
  intro z _
  rw [abs_of_pos (by positivity),coefA]
  exact one_div_le_one_div_of_le (by positivity)
    (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg z)))

theorem exact_F (hv : v ∈ J) (hw : w ∈ J) :
    |F v-F w| ≤ coefA*|V v-V w| + coefB*|R v-R w| := by
  have h {a} (ha : a ∈ J) : F a = curve (V a)-log (R a) ∧ √0.027 ≤ R a := by
    obtain ⟨_,h2,h3,h4,h5,h6,_⟩ := coords ha
    have hu := ha.2
    unfold F curve
    rw [log_div (by positivity) h5.ne',h3]
    exact ⟨rfl,(sqrt_le_iff.mpr ⟨h5.le,by linarith⟩)⟩
  have hl : |log (R v)-log (R w)| ≤ coefB*|R v-R w| := by
    have h0 : (0:ℝ) < √0.027 := by positivity
    refine logs (g := fun z => z⁻¹) (h hv).2 (h hw).2
      (fun z hz => hasDerivAt_log (h0.trans_le hz).ne') ?_
    intro z hz
    have hz' := h0.trans_le hz
    dsimp only
    rw [abs_of_pos (by positivity),inv_eq_one_div]
    exact one_div_le_one_div_of_le h0 hz
  rw [(h hv).1,(h hw).1,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (exact_curve (coords hv).2.2.2.2.2.1.le (coords hw).2.2.2.2.2.1.le) hl)

theorem exact_ratio (hv : v ∈ J) (hw : w ∈ J) (hne : v ≠ w) :
    |R v-R w|/|V v-V w| = (V v+V w)/(R v+R w) ∧ (V v+V w)/(R v+R w) ≤ 1/3 := by
  obtain ⟨_,hv1,hv2,_,hr,hs,hv3⟩ := coords hv
  obtain ⟨_,hw1,hw2,_,hr',hs',hw3⟩ := coords hw
  have hz : 0 < |V v-V w| := abs_pos.mpr (sub_ne_zero.mpr fun he =>
    hne (by rw [he] at hv2;linarith))
  have he : (R v-R w)*(R v+R w) = (V w-V v)*(V v+V w) := by linarith
  rw [div_eq_div_iff hz.ne' (add_pos hr hr').ne',
    div_le_div_iff₀ (add_pos hr hr') (by norm_num)]
  have ha := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos (add_pos hr hr'),abs_of_pos (add_pos hs hs'),
    abs_sub_comm (V w),mul_comm _ (V v+V w)] at ha
  exact ⟨ha,by linarith⟩

end
end RenewalQEC.Distance.TwoRecords
