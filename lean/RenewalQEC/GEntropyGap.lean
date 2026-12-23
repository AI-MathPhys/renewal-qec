import RenewalQEC.GEntropyTilt
import RenewalQEC.GExceptional

/-! # G.1. Both opposite shifts are strictly dominated, including at equality -/
namespace RenewalQEC.Distance.SuppG.Entropy
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {μ A C F : X → ℝ} {t : ℝ}

open Interval
variable {K m : ℕ} {p v w : ℝ}

theorem physical_gap (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hne : v ≠ w) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hm : ∀ u ∈ Set.Icc (0:ℝ) 1, Z K p v w t ≤ Z K p v w u)
    (hb : 1 ≤ Z K p v w t) (s : Bool) :
    let ν := normal (mix (SuppG.A K p v) (SuppG.A K p w ∘ toggle true) t)
    J ν (SuppG.A K p v ∘ toggle s) < J ν (SuppG.A K p v) := by
  obtain ⟨m,hd⟩ := (distance_grows K).exists
  let P := G.law hd hv
  let Q := G.law hd hw
  let U := mix P.scaled (Q.rival true) t
  let W := mix P.scaled (P.rival s) (1/2)
  have hu : 1 ≤ ∑ i, U i := hb
  have hu' := zero_lt_one.trans_le hu
  have hw' : ∑ i, W i ≤ 1 := (P.half_sum s).le.trans
    ((div_le_one P.base_pos).mpr (le_max_right _ _))
  have hw0 : 0 < ∑ i, W i := (div_pos P.aff_pos P.base_pos).trans_eq (P.half_sum s).symm
  have ha : J (normal U) P.scaled = ∑ i, U i :=
    (optimal P.scaled_pos (Q.rival_pos true) ht hm hu').1
  obtain ⟨hp,hn⟩ := normalized (mix_pos P.scaled_pos (Q.rival_pos true) t) hu'
  obtain ⟨hl,he⟩ := symmetric hp hn P.scaled_pos (P.rival_pos s) hw0
  change J (normal U) (P.rival s) < J (normal U) P.scaled
  by_contra! h
  have hx : 1 ≤ √(J (normal U) P.scaled * J (normal U) (P.rival s)) := by
    have hj := hu.trans_eq ha.symm
    exact (le_sqrt (by norm_num) (mul_nonneg (zero_le_one.trans hj)
      (zero_le_one.trans (hj.trans h)))).mpr (by rw [one_pow]; exact one_le_mul_of_one_le_of_one_le hj (hj.trans h))
  have hW : (∑ i, W i) = 1 := le_antisymm hw' (hx.trans hl)
  have hU : (∑ i, U i) = 1 := by
    have hy := (sqrt_le_iff.mp (hl.trans hw')).2
    have hz := mul_le_mul_of_nonneg_left h (zero_le_one.trans (hu.trans_eq ha.symm))
    rw [← ha] at hu ⊢
    nlinarith
  have hv' : normal U = normal W := he.mp (le_antisymm hl (hw'.trans hx))
  have h4 : P.aff = P.base := (div_eq_one_iff_eq P.base_pos.ne').mp
    ((P.half_sum s).symm.trans hW)
  have h5 : P.c ≠ Q.c := fun h => hne (mul_left_cancel₀ G.hp.ne' h)
  apply Law.distinct_tilts (G.physical hd hv) (G.physical hd hw) h5 h4 ht s
  change U = W
  funext i
  simpa only [normal,hU,hW,div_one] using congrFun hv' i

end
end RenewalQEC.Distance.SuppG.Entropy
