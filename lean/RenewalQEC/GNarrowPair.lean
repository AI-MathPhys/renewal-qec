import RenewalQEC.GNarrowDiagonal

/-! # G.2. A uniform pair bound on the certified narrow interval -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def augmented (v w : ℝ) := F v w + 5.38*(w-v)^2
def gradient (v w : ℝ) := G v w + 10.76*(w-v)

theorem deriv_augmented (v : ℝ) (hw : w ∈ J) :
    HasDerivAt (augmented v) (gradient v w) w := by
  convert (deriv_F v hw).add ((((hasDerivAt_id' w).sub_const v).pow 2).const_mul 5.38) using 1
  simp only [gradient]
  norm_num
  ring

theorem deriv_gradient (v : ℝ) (hw : w ∈ J) :
    HasDerivAt (gradient v) ((∑ z, curv v w z)+10.76) w := by
  simpa only [mul_one] using
    (deriv_G v hw).add (((hasDerivAt_id' w).sub_const v).const_mul 10.76)

theorem mean_between {g h : ℝ → ℝ} (hd : ∀ z ∈ J, HasDerivAt g (h z) z)
    (ha : a ∈ J) (hb : b ∈ J) (he : a < b) :
    ∃ z ∈ Set.Ioo a b, z ∈ J ∧ h z = (g b-g a)/(b-a) := by
  have hh : Set.Icc a b ⊆ J := Set.Icc_subset_Icc ha.1 hb.2
  obtain ⟨z,hz,h1⟩ := exists_hasDerivAt_eq_slope g h he
    (fun z h => (hd z (hh h)).continuousAt.continuousWithinAt)
    (fun z h => hd z (hh (Set.Ioo_subset_Icc_self h)))
  exact ⟨z,hz,hh (Set.Ioo_subset_Icc_self hz),h1⟩

theorem gradient_mono (hv : v ∈ J) (ha : a ∈ J) (hb : b ∈ J) (he : a < b) :
    gradient v b ≤ gradient v a := by
  obtain ⟨z,_,hz,hh⟩ := mean_between (fun _ h => deriv_gradient v h) ha hb he
  have hu := curvature hv hz
  have hd : (gradient v b-gradient v a)/(b-a) ≤ 0 := by rw [← hh]; linarith
  rw [div_le_iff₀ (sub_pos.mpr he)] at hd
  linarith

theorem upper_F (hv : v ∈ J) (hw : w ∈ J) : F v w ≤ 1-5.38*(w-v)^2 := by
  have hh : gradient v v = 0 := by simp [gradient,stationary hv]
  have h0 : augmented v v = 1 := by simp [augmented,diagonal hv]
  suffices augmented v w ≤ augmented v v by rw [h0,augmented] at this; linarith
  rcases lt_trichotomy w v with h|rfl|h
  · obtain ⟨z,hz,hj,he⟩ := mean_between (fun _ h => deriv_augmented v h) hw hv h
    have hs := gradient_mono hv hj hv hz.2
    rw [hh,he,le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · exact le_rfl
  obtain ⟨z,hz,hj,he⟩ := mean_between (fun _ h => deriv_augmented v h) hv hw h
  have hs := gradient_mono hv hv hj hz.1
  rw [hh,he,div_le_iff₀ (sub_pos.mpr h)] at hs
  linarith

theorem pair_bound (hv : v ∈ J) (hw : w ∈ J) :
    pairBase 2 0.03 v w ≤ Z 2 0.03 v w (tilt v w) ∧
    Z 2 0.03 v w (tilt v w) ≤ 1-5.38*(w-v)^2 := by
  obtain ⟨t,_,he,hm⟩ := pair_min model (interiorJ hv) (interiorJ hw)
  rw [← he]
  have hn := tilt_box hv hw
  exact ⟨hm _ ⟨by linarith [hn.1],by linarith [hn.2]⟩,
    (F_eq hv hw).ge.trans (upper_F hv hw)⟩

theorem finite_recovery {V : Set ℝ} (hf : V.Finite) (hn : V.Nontrivial) (hv : V ⊆ J) :
    ∃ A C : ℝ, A ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < C ∧
      ∀ᶠ m in atTop, D 2 m 0.03 V ≤ C*A^(2*m+1) := by
  obtain ⟨a,h,ha,⟨C,hC,he⟩,_⟩ := finite_list model hf hn (fun _ hx => interiorJ (hv hx))
  obtain ⟨v,hv',w,hw,hne,rfl⟩ := h.1
  obtain ⟨hl,hu⟩ := pair_bound (hv hv') (hv hw)
  exact ⟨_,C,⟨ha,(hl.trans hu).trans_lt
    (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)])⟩,hC,he⟩

end
end RenewalQEC.Distance.Narrow
