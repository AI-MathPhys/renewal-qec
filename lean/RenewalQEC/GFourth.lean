import RenewalQEC.GWordOracle

/-! # C.4. Fourth likelihood moment for both orders of any pair in J -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


def fourth (x y : ℝ) := x^4 / y^3

theorem fourth_le {x y u l : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) (hl : 0 < l) (hy : l ≤ y) :
    fourth x y ≤ fourth u l :=
  div_le_div₀ (show 0 ≤ u^4 by positivity) (pow_le_pow_left₀ hx hu _)
    (pow_pos hl _) (pow_le_pow_left₀ hl.le hy _)

theorem common_support (_hv : v ∈ J) (hw : w ∈ J) (z : Site 2) :
    law w z = 0 → law v z = 0 := by
  obtain ⟨⟨al,_⟩,⟨bl,_⟩,⟨cl,_⟩⟩ := ranges hw
  rw [site_eq,site_eq v]
  unfold site single
  split_ifs <;> intro h <;> first | rfl | linarith

theorem fourth_site (hv : v ∈ J) (hw : w ∈ J) :
    ∑ z, fourth (law v z) (law w z) ≤ 1.14 := by
  let f := fun i => fourth (law v (i,true)) (law w (i,true)) +
    fourth (law v (i,false)) (law w (i,false))
  have hh (i : Mask 2) : f i =
      (if i = flat 2 false then fourth (b v) (b w)+fourth (a v) (a w) else 0) +
      (if i = flat 2 true then fourth (b v) (b w)+fourth (c v) (c w) else 0) +
      (if interior i then 0.03 else 0) := by
    unfold f
    rw [site_eq v,site_eq w]
    by_cases ha : i = flat 2 false
    · have hn : ¬ interior (flat 2 false) := fun h => (interior_not_flat h (by decide)).1 rfl
      simp [site,single,ha,hn,(flat_ne (by decide : 0 < 2)).symm]
    by_cases hb : i = flat 2 true
    · have hn : ¬ interior (flat 2 true) := fun h => (interior_not_flat h (by decide)).2 rfl
      simp [site,single,hb,hn,flat_ne (by decide : 0 < 2)]
    by_cases hi : interior i <;> norm_num [site,single,ha,hb,hi,fourth]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change ∑ i, f i ≤ _
  rw [sum_congr rfl (fun i _ => hh i),sum_add_distrib,sum_add_distrib,mid_sum (fun _ => 0.03)]
  obtain ⟨⟨la,ua⟩,⟨lb,ub⟩,⟨lc,uc⟩⟩ := ranges hv
  obtain ⟨⟨ha,_⟩,⟨hb,_⟩,⟨hc,_⟩⟩ := ranges hw
  have h1 := fourth_le (by linarith : 0 ≤ a v) ua (by norm_num) ha
  have h2 := fourth_le (by linarith : 0 ≤ b v) ub (by norm_num) hb
  have h3 := fourth_le (by linarith : 0 ≤ c v) uc (by norm_num) hc
  norm_num [fourth] at h1 h2 h3 ⊢
  linarith

theorem fourth_product (hv : v ∈ J) (hw : w ∈ J) (d : ℕ) :
    ∑ x : Fin d → Site 2, fourth (iidMass (law v) x) (iidMass (law w) x) ≤ 1.14^d := by
  have hh : (0:ℝ) ≤ ∑ i, fourth (law v i) (law w i) := sum_nonneg fun i _ =>
    div_nonneg (by positivity) (pow_nonneg (nn hw i) _)
  simp only [fourth,iidMass,← prod_pow,← prod_div_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin d => fun i => (law v i)^4/(law w i)^3)]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (show ∏ _ : Fin d, (∑ i, fourth (law v i) (law w i)) ≤ 1.14^d from by
      rw [prod_const,card_univ,Fintype.card_fin]; exact pow_le_pow_left₀ hh (fourth_site hv hw) d)

end
end RenewalQEC.Distance.TwoRecords.Words
