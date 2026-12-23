import RenewalQEC.GPairedRate
import RenewalQEC.GPairedCharge

/-! # G.3. The certified one-record rate lower bounds actual relative risk -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

variable {m : ℕ} {v : ℝ}

variable {S : Set ℝ}

theorem compare (δ : Policy m) (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1)) :
    √((2:ℝ)*m+2)*overlap left right (2*m+1) ≤ 42*total δ 0.03 + 42*total δ 0.10 := by
  refine le_trans ?_ (add_le_add (charge_bound δ false leftJ hd) (charge_bound δ true rightJ hd))
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (sqrt_nonneg _)
  let a := iidMass left x
  let b := iidMass right x
  change min a b ≤ a*loss δ false x + b*loss δ true x
  calc
    _ = min a b*(loss δ false x+loss δ true x) := by rw [loss_total,mul_one]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (loss_nn δ _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (loss_nn δ _))

theorem full_floor (hs : S ⊆ Set.Ioo 0 1) (hv : 0.03 ∈ S) (hw : 0.10 ∈ S)
    (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1)) :
    √((2:ℝ)*m+2)*overlap left right (2*m+1)/84 ≤
      1 + cost 2 m 0.03 S (samples (source 2 0.03) (2*m+1)) := by
  let A := samples (source 2 0.03) (2*m+1)
  have hA := (model.source_sampling hs).samples_ok (2*m+1)
  letI : Nonempty (Policy m) := ⟨fun _ => design 2 m 0.03 0⟩
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun δ => ?_
  have hu (u) (h : u ∈ S) : paid 0.03 A δ u ≤ sSup (paid 0.03 A δ '' S) :=
    le_csSup ⟨_,Set.forall_mem_image.mpr fun _ h' =>
      (model.paid_bounds (hs.trans Set.Ioo_subset_Ico_self) hA δ h').2⟩ (Set.mem_image_of_mem _ h)
  have h := compare δ hd
  change _ ≤ 42*(1+paid 0.03 A δ 0.03)+42*(1+paid 0.03 A δ 0.10) at h
  change _ ≤ sSup (paid 0.03 A δ '' S)
  linarith only [h,hu _ hv,hu _ hw]

theorem ignore (hs : S ⊆ Set.Ioo 0 1) (hn : S.Nonempty) (m : ℕ) :
    cost 2 m 0.03 S (samples (source 2 0.03) (2*m+1)) ≤ D 2 m 0.03 S := by
  have hi := hs.trans Set.Ioo_subset_Ico_self
  rw [model.paper_penalty hi]
  have ha := (model.source_sampling hs).samples_ok (2*m+1)
  refine le_csInf ⟨_,design 2 m 0.03 0,rfl⟩ ?_
  rintro _ ⟨δ,rfl⟩
  refine (model.cost_bounds hi hn ha (fun _ => δ)).2.trans_eq ?_
  unfold worst
  refine congrArg sSup (Set.image_congr fun u hu => ?_)
  rw [paid,← sum_mul,(ha u hu).2,one_mul]

theorem one_record_rate (hs : S ⊆ Set.Ioo 0 1) (hv : 0.03 ∈ S) (hw : 0.10 ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      c*rate^(2*m+1) ≤ 1 + cost 2 m 0.03 S (samples (source 2 0.03) (2*m+1)) ∧
      c*rate^(2*m+1) ≤ 1 + recordCost 2 m 0.03 S 1 ∧
      c*rate^(2*m+1) ≤ 1 + D 2 m 0.03 S := by
  obtain ⟨c,_,hc,_,h⟩ := sharp
  refine ⟨c/84,by positivity,?_⟩
  filter_upwards [distance_grows 2] with m hd
  have hl := (h (2*m+1)).1
  rw [show ((↑(2*m+1):ℝ)+1)=2*m+2 by push_cast; ring] at hl
  have he := (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 84)).trans
    (full_floor hs hv hw hd)
  rw [← div_mul_eq_mul_div] at he
  have hr := (record_bracket model hs ⟨_,hv⟩ m 1).1
  rw [Nat.mul_one] at hr
  exact ⟨he,he.trans (add_le_add_right hr _),he.trans (add_le_add_right (ignore hs ⟨_,hv⟩ m) _)⟩

end
end RenewalQEC.Distance.OneRecord.Paired
