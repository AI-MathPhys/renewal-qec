import RenewalQEC.GNarrowMesh
import RenewalQEC.GNarrowTangent

/-! # G.2. Interpolating the risk of one rule across the narrow interval -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

variable {m : ℕ} {u : ℝ}

def jointWeight (y : Pattern 2 m) (v : ℝ) :=
  iidMass (prior v) y * (base v ^ (2*m+1))⁻¹

theorem supports_joint (hv : v ∈ J) (y : Pattern 2 m) :
    Supports v (10000000*widthD m) (jointWeight y) := by
  have h := (mass_support hv y).mul (base_support hv (2*m+1))
  have he : (↑(2*m+1:ℕ)*10000000+0:ℝ) = 10000000*widthD m := by
    unfold widthD; push_cast; ring
  rw [he] at h
  exact h

theorem interpolate {f : ℝ → ℝ} (hf : Supports v (10000000*widthD m) f)
    (hu : u ∈ J) (hw : w ∈ J) (hl : u ≤ v) (hr : v ≤ w)
    (hd : widthD m*(w-u)^2 ≤ 1) :
    f v ≤ exp 10000000 * (f u + f w) := by
  obtain ⟨hp,b,hb⟩ := hf
  have h0 (a : ℝ) (ha : a ∈ J) : 0 ≤ f a :=
    (mul_nonneg hp (exp_pos _).le).trans (hb a ha)
  have h (a : ℝ) (ha : a ∈ J) (hh : |a-v| ≤ w-u) (hs : 0 ≤ b*(a-v)) :
      f v*exp (-10000000) ≤ f a := by
    have ht : (a-v)^2 ≤ (w-u)^2 := sq_le_sq.mpr (hh.trans (le_abs_self _))
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [hs,hd,mul_le_mul_of_nonneg_left ht (width_pos m).le] :
      (-10000000:ℝ) ≤ b*(a-v)-10000000*widthD m*(a-v)^2)) hp).trans (hb a ha)
  rw [← div_le_iff₀' (exp_pos _),div_eq_mul_inv,← exp_neg]
  rcases le_total 0 b with hb'|hb'
  · exact (h w hw (abs_le.mpr ⟨by linarith,by linarith⟩)
      (mul_nonneg hb' (sub_nonneg.mpr hr))).trans (le_add_of_nonneg_left (h0 _ hu))
  · exact (h u hu (abs_le.mpr ⟨by linarith,by linarith⟩)
      (mul_nonneg_of_nonpos_of_nonpos hb' (sub_nonpos.mpr hl))).trans
        (le_add_of_nonneg_right (h0 _ hw))

def bill (g : Row 2 m → Bool) (v : ℝ) :=
  ∑ y : Pattern 2 m,
    if g (clean y) = label y then 0 else jointWeight y v

theorem bill_interp (g : Row 2 m → Bool)
    (hv : v ∈ J) (hu : u ∈ J) (hw : w ∈ J) (hl : u ≤ v) (hr : v ≤ w)
    (hd : widthD m*(w-u)^2 ≤ 1) :
    bill g v ≤ exp 10000000 * (bill g u + bill g w) := by
  simp only [bill,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  split
  · simp
  · exact interpolate (supports_joint hv y) hu hw hl hr hd

def fee (g : Row 2 m → Bool) (v : ℝ) :=
  1+excess 0.03 (deterministicDecoder g) v

theorem bill_eq (g : Row 2 m → Bool) (hv : v ∈ J) :
    bill g v = fee g v * bayesRisk (table 2 m 0.03 v) / base v^(2*m+1) := by
  have hp := model.pos (Set.Ioo_subset_Ico_self (interiorJ hv)) m
  have he : fee g v * bayesRisk (table 2 m 0.03 v) =
      risk (table 2 m 0.03 v) (deterministicDecoder g) := by
    rw [fee,excess,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    ring
  rw [he]
  unfold table
  rw [decision_sum,sum_div,bill]
  refine sum_congr rfl fun y _ => ?_
  split
  · simp
  · rw [div_eq_mul_inv]; rfl

end
end RenewalQEC.Distance.Narrow
