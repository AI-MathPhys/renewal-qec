import RenewalQEC.GStrip

/-! # G.5. The varying source law and terminal readout for a strip -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

structure Good (p v q r : ℝ) : Prop where
  bulk : p ∈ Set.Ioc (0:ℝ) 0.01
  recur : v ∈ Set.Icc (0:ℝ) 1
  early : q ∈ Set.Icc (0:ℝ) 1
  late : r ∈ Set.Ico (0:ℝ) (1/2)

def law (s : Region m) (p v r : ℝ) (u : Pos m) : Site 2 → ℝ :=
  measured (if u.2 = center m then 0.03 else p) (if inside s u.2 then v else 0.03) r

def weightAt (s : Region m) (p v q r : ℝ) (x : Trial m) :=
  (∏ i, law s p v r i (x.1 i))*∏ i, bern q (x.2 i)

def target (x : Trial m) := (outcome x).2
def table (s : Region m) (p v q r : ℝ) :=
  Distance.joint (weightAt s p v q r) observedBits target

theorem law_one (s : Region m) (p v r : ℝ) (u : Pos m) : ∑ z, law s p v r u z = 1 :=
  measured_one _ _ _

theorem noise_one (m : ℕ) (q : ℝ) :
    (∑ e : Early m → Bool, ∏ i, bern q (e i)) = 1 := by
  rw [← Fintype.prod_sum (fun _ : Early m => bern q)]
  exact prod_eq_one fun _ _ => by simp [bern]

theorem law_nn (h : Good p v q r) (s : Region m) (u : Pos m) (z : Site 2) :
    0 ≤ law s p v r u z := by
  have hh {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 0.03) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      ∀ z, 0 ≤ source 2 a b z := by
    unfold source renewal
    push_cast
    exact fun z => site_nn (by nlinarith [ha.1,ha.2,hb.1])
      (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) (mul_nonneg ha.1 hb.1) ha.1 z
  have ha : (if u.2 = center m then 0.03 else p) ∈ Set.Icc (0:ℝ) 0.03 := by
    split
    · norm_num
    exact ⟨h.bulk.1.le,by linarith [h.bulk.2]⟩
  have hb : (if inside s u.2 then v else 0.03) ∈ Set.Icc (0:ℝ) 1 := by
    split
    · exact h.recur
    norm_num
  exact add_nonneg (mul_nonneg (by linarith [h.late.2] : 0 ≤ 1-r) (hh ha hb z))
    (mul_nonneg h.late.1 (hh ha hb _))

theorem weight_nn (h : Good p v q r) (s : Region m) (x : Trial m) :
    0 ≤ weightAt s p v q r x :=
  mul_nonneg (prod_nonneg fun _ _ => law_nn h s _ _) (flips_nonneg h.early _)

theorem table_nn (h : Good p v q r) (s : Region m) (y : Data m) (b : Bool) :
    0 ≤ table s p v q r y b :=
  joint_nn (weight_nn h s) observedBits target y b

theorem mid_law (s : Region m) (i : Axis m) :
    law s p v r (Column.mid i) = measured 0.03 v r := by
  have h : inside s (center m) := ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  simp [law,Column.mid,h]

end
end RenewalQEC.Distance.Surface.Square.Strip
