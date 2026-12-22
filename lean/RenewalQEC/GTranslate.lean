import RenewalQEC.GThree
import RenewalQEC.GRecordBudget
import RenewalQEC.GConvolution

/-! # G.3. All eight possible relative shifts of a calibration history -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval

theorem model : Model 2 0.03 := ⟨by decide,by norm_num,by norm_num⟩
theorem interiorJ : J ⊆ Set.Ioo (0:ℝ) 1 := by
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

def law (v : ℝ) := source 2 0.03 v
variable {v w : ℝ}

theorem nn (hv : v ∈ J) : ∀ i, 0 ≤ law v i := (model.source_sampling interiorJ v hv).1

theorem no_shift (hv : v ∈ J) (_hw : w ∈ J) :
    siteAffinity (law v) (law w) = rho v w := by
  classical
  let f := fun i => √(law v (i,true)*law w (i,true)) + √(law v (i,false)*law w (i,false))
  have hh (i : Mask 2) : f i =
      (if i = flat 2 false then R v*R w+U v*U w else 0) +
      (if i = flat 2 true then R v*R w+V v*V w else 0) +
      (if interior i then 0.03 else 0) := by
    have hl := hv.1
    have hu := hv.2
    have h1 : 0 ≤ 0.03*(1-v) := by linarith
    have h2 : 0 ≤ 0.91+0.03*v := by linarith
    have h3 : 0 ≤ 0.03*v := by linarith
    have eq (x : ℝ) : 1-(↑(2:ℕ):ℝ)*0.03-0.03*(1-x) = 0.91+0.03*x := quiet x
    by_cases ha : i = flat 2 false
    · have hn : ¬ interior (flat 2 false) := fun h => (interior_not_flat h (by decide)).1 rfl
      simp only [f,law,source,renewal,site,single,eq,hn,ha,(flat_ne (by decide : 0 < 2)).symm,
        Bool.false_eq_true,if_false,if_true,true_or,sqrt_mul h1,sqrt_mul h2,add_zero,U,R]
    by_cases hb : i = flat 2 true
    · have hn : ¬ interior (flat 2 true) := fun h => (interior_not_flat h (by decide)).2 rfl
      simp only [f,law,source,renewal,site,single,hb,hn,flat_ne (by decide : 0 < 2),
        Bool.false_eq_true,if_false,if_true,or_true,sqrt_mul h1,sqrt_mul h3,add_zero,zero_add,V,R]
    by_cases hi : interior i <;>
      simp [f,law,source,renewal,site,single,ha,hb,hi,sqrt_mul_self (by norm_num : (0:ℝ) ≤ 0.03)]
  rw [siteAffinity,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change ∑ i, f i = _
  rw [sum_congr rfl (fun i _ => hh i),sum_add_distrib,sum_add_distrib,mid_sum (fun _ => 0.03)]
  simp [rho]
  ring

def zero : Site 2 := (flat 2 false,false)

theorem quiet_site (hv : v ∈ J) : 0.91 ≤ law v zero := by
  change 0.91 ≤ quietMass 2 0.03 v
  rw [quiet]; linarith [hv.1]

theorem rho_floor (hv : v ∈ J) (hw : w ∈ J) : 0.91 ≤ rho v w := by
  rw [← no_shift hv hw]
  refine le_trans ?_ (single_le_sum (f := fun i => √(law v i*law w i))
    (fun i _ => sqrt_nonneg _) (mem_univ zero))
  rw [le_sqrt (by norm_num) (mul_nonneg (nn hv _) (nn hw _)),sq]
  exact mul_le_mul (quiet_site hv) (quiet_site hw) (by norm_num) (nn hv _)

def shift (a : Site 2) : Site 2 ≃ Site 2 :=
  (show Function.Involutive (move a.1 a.2) from fun z => by simp [move,mx_cancel]).toPerm

theorem displaced (a : Site 2) (ha : a ≠ zero) : shift a zero ≠ zero := by
  have h : shift a zero = a := by
    apply Prod.ext
    · funext i; change (a.1 i ^^ false) = a.1 i; simp
    · change (a.2 ^^ false) = a.2; simp
  rw [h]; exact ha

theorem shift_cap (hv : v ∈ J) (hw : w ∈ J) (a : Site 2) (ha : a ≠ zero) :
    siteAffinity (law v) (law w ∘ shift a) ≤ 0.60 := by
  let A := law v
  let B := law w ∘ shift a
  have hA : ∑ i, A i = 1 := source_one (by decide : 0 < 2) _ _
  have hB : ∑ i, B i = 1 := ((shift a).sum_comp (law w)).trans (source_one (by decide : 0 < 2) _ _)
  have hb : ∀ i, 0 ≤ B i := fun i => nn hw _
  have h1 : ∑ i ∈ univ.erase zero, A i ≤ 0.09 := by
    rw [sum_erase_eq_sub (mem_univ _),hA]; unfold A; linarith [quiet_site hv]
  have h2 : B zero ≤ 0.09 := by
    refine (single_le_sum (f := law w) (fun i _ => nn hw i)
      (mem_erase.mpr ⟨displaced _ ha,mem_univ _⟩)).trans ?_
    rw [sum_erase_eq_sub (mem_univ _),show ∑ i, law w i = 1 from source_one (by decide : 0 < 2) _ _]
    linarith [quiet_site hw]
  have h3 : A zero ≤ 1 := (single_le_sum (f := A) (fun i _ => nn hv i) (mem_univ _)).trans_eq hA
  have h4 : ∑ i ∈ univ.erase zero, B i ≤ 1 := by
    rw [sum_erase_eq_sub (mem_univ _),hB]; linarith [hb zero]
  have h5 : √(A zero*B zero) ≤ 0.30 := sqrt_le_iff.mpr ⟨by norm_num,
    by linarith [mul_le_of_le_one_left (hb zero) h3]⟩
  have hl := sum_mul_sq_le_sq_mul_sq (univ.erase zero) (fun i => √(A i)) (fun i => √(B i))
  have hn : ∀ i, 0 ≤ A i := nn hv
  simp only [sq_sqrt (hn _),sq_sqrt (hb _),← sqrt_mul (hn _)] at hl
  have hh : (∑ i ∈ univ.erase zero, √(A i*B i)) ≤ 0.30 := by
    apply le_of_sq_le_sq _ (by norm_num)
    exact hl.trans ((mul_le_mul h1 h4 (sum_nonneg fun i _ => hb i) (by norm_num)).trans
      (by norm_num))
  change ∑ i, √(A i*B i) ≤ _
  rw [← add_sum_erase _ _ (mem_univ zero)]; linarith

theorem all_shifts (hv : v ∈ J) (hw : w ∈ J) (a : Site 2) :
    siteAffinity (law v) (law w ∘ shift a) ≤ rho v w := by
  by_cases ha : a = zero
  · have h : law w ∘ shift a = law w := by
      funext i
      rw [ha,Function.comp_apply]
      exact congrArg (law w) (show shift zero i = i from move_zero _)
    rw [h,no_shift hv hw]
  exact (shift_cap hv hw a ha).trans (by linarith [rho_floor hv hw])

end
end RenewalQEC.Distance.TwoRecords
