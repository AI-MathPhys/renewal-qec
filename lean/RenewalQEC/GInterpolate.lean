import RenewalQEC.GTangents

/-! # G.3. Interpolation of the joint risk for the same syndrome rule -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG
variable {v w u : ℝ} {m : ℕ}

abbrev Full (m : ℕ) := Fin ((2*m+1)*2) → Site 2

def see (x : Full m) : Cal m := clean ∘ rowsOf (2*m+1) 2 x

def jointWeight (x : Full m) (y : Pattern 2 m) (v : ℝ) :=
  iidMass (law v) x * iidMass (law v) y * (base v ^ (2*m+1))⁻¹

theorem supports_joint (hv : v ∈ J) (x : Full m) (y : Pattern 2 m) :
    Supports v (6000*widthD m) (jointWeight x y) := by
  have h := ((mass_support hv x).mul (mass_support hv y)).mul (base_support hv (2*m+1))
  have he : ((↑((2*m+1)*2):ℝ)*2000+↑(2*m+1)*2000)+0 = 6000*widthD m := by
    unfold widthD; push_cast; ring
  rw [he] at h
  exact h

theorem interpolate {f : ℝ → ℝ} (hf : Supports v (6000*widthD m) f)
    (hu : u ∈ J) (hw : w ∈ J) (hl : u ≤ v) (hr : v ≤ w)
    (hd : widthD m*(w-u)^2 ≤ 1) :
    f v ≤ exp 6000 * (f u + f w) := by
  obtain ⟨hp,b,hb⟩ := hf
  have h0 (a : ℝ) (ha : a ∈ J) : 0 ≤ f a :=
    (mul_nonneg hp (exp_pos _).le).trans (hb a ha)
  have h (a : ℝ) (ha : a ∈ J) (hh : |a-v| ≤ w-u) (hs : 0 ≤ b*(a-v)) :
      f v*exp (-6000) ≤ f a := by
    have ht : (a-v)^2 ≤ (w-u)^2 := sq_le_sq.mpr (hh.trans (le_abs_self _))
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [hs,hd,mul_le_mul_of_nonneg_left ht (width_pos m).le] :
      (-6000:ℝ) ≤ b*(a-v)-6000*widthD m*(a-v)^2)) hp).trans (hb a ha)
  rw [← div_le_iff₀' (exp_pos _),div_eq_mul_inv,← exp_neg]
  rcases le_total 0 b with hb'|hb'
  · exact (h w hw (abs_le.mpr ⟨by linarith,by linarith⟩)
      (mul_nonneg hb' (sub_nonneg.mpr hr))).trans (le_add_of_nonneg_left (h0 _ hu))
  · exact (h u hu (abs_le.mpr ⟨by linarith,by linarith⟩)
      (mul_nonneg_of_nonpos_of_nonpos hb' (sub_nonpos.mpr hl))).trans
        (le_add_of_nonneg_right (h0 _ hw))

def bill (g : Cal m → Row 2 m → Bool) (v : ℝ) :=
  ∑ x : Full m, ∑ y : Pattern 2 m,
    if g (see x) (clean y) = label y then 0 else jointWeight x y v

theorem bill_interp (g : Cal m → Row 2 m → Bool)
    (hv : v ∈ J) (hu : u ∈ J) (hw : w ∈ J) (hl : u ≤ v) (hr : v ≤ w)
    (hd : widthD m*(w-u)^2 ≤ 1) :
    bill g v ≤ exp 6000 * (bill g u + bill g w) := by
  simp only [bill,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split
  · simp
  · exact interpolate (supports_joint hv x y) hu hw hl hr hd

def fee (g : Cal m → Row 2 m → Bool) (v : ℝ) :=
  1+paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) v

theorem see_law (m : ℕ) : Observes (samples (source 2 0.03) ((2*m+1)*2)) (cal m) see :=
  (rows_observed _ (2*m+1) 2).trans ((observes_map _ (clean (n := 2*m))).sample 2)

theorem bill_eq (g : Cal m → Row 2 m → Bool) (hv : v ∈ J) :
    bill g v = fee g v * bayesRisk (table 2 m 0.03 v) / base v^(2*m+1) := by
  let R := fun x => risk (table 2 m 0.03 v) (deterministicDecoder (g x))
  let B := bayesRisk (table 2 m 0.03 v)
  have hb : 0 < B := model.pos (Set.Ioo_subset_Ico_self (interiorJ hv)) m
  have eq : fee g v * B = ∑ x, cal m v x*R x := by
    change (1+(∑ x, cal m v x*((R x-B)/B)))*B = _
    simp only [← mul_div_assoc,← sum_div,add_mul,one_mul,div_mul_cancel₀ _ hb.ne',
      mul_sub,sum_sub_distrib,← sum_mul,(sampling m _ hv).2]
    ring
  rw [eq,← see_law m v R,sum_div,bill]
  refine sum_congr rfl fun x _ => ?_
  unfold R table
  rw [decision_sum,mul_sum,sum_div]
  refine sum_congr rfl fun y _ => ?_
  split
  · simp
  · rw [div_eq_mul_inv]; rfl

end
end RenewalQEC.Distance.TwoRecords
