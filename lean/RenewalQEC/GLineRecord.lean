import RenewalQEC.GLineMoment

/-! # G.4. Removing the initial independent mask and recovering the edge observation formula -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

abbrev Record (n : ℕ) := (Fin (n+1) → Bool) × (Fin n → Mask 2)

def augment (n : ℕ) : Mask 2 × Record n ≃ Word (n+1) where
  toFun z i := (z.2.1 i,(Fin.cons z.1 z.2.2 : Fin (n+1) → Mask 2) i)
  invFun z := ((z 0).2,fun i => (z i).1,fun i => (z i.succ).2)
  left_inv := by
    rintro ⟨a,x,y⟩
    simp
  right_inv := by
    intro z
    funext i; cases i using Fin.cases <;> simp

def opposite (z : Record n) : Record n := (fun i => !(z.1 i),z.2)

theorem augment_flip (a : Mask 2) (z : Record n) :
    flip (augment n (a,z)) = augment n (a,opposite z) := rfl

def joint (v q r : ℝ) (z : Record n) :=
  ∑ h : Hidden (n+1), (∏ i, measured 0.03 v r (h i,z.1 i)) *
    ∏ i : Fin n, edge q (z.2 i) (h i.castSucc) (h i.succ)

theorem F_augment (v q r : ℝ) (a : Mask 2) (z : Record n) :
    F v q r (augment n (a,z)) = 1/4*joint v q r z := by
  unfold F joint
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have he (i : Fin n) : emission q (augment n (a,z)) h i.succ =
      edge q (z.2 i) (h i.castSucc) (h i.succ) := by
    rw [emission,dif_neg (by simp)]
    change edge q ((Fin.cons a z.2 : Fin (n+1) → Mask 2) i.succ) (h i.castSucc) (h i.succ) = _
    rw [Fin.cons_succ]
  unfold weight siteFactor
  rw [prod_mul_distrib,Fin.prod_univ_succ (fun i => emission q (augment n (a,z)) h i)]
  simp only [he,show emission q (augment n (a,z)) h 0 = 1/4 by simp [emission]]
  rw [mul_left_comm]
  rfl

theorem joint_pos (hv : Valid v q r) (z : Record n) : 0 < joint v q r z := by
  have h := F_pos hv (augment n (flat 2 false,z))
  rw [F_augment] at h
  linarith

theorem erase_mask (f : Record n → ℝ) :
    (∑ x : Mask 2 × Record n, (1:ℝ)/4*f x.2) = ∑ z, f z := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have he : Fintype.card (Mask 2) = 4 := by simp [Mask]
  rw [he]
  push_cast
  ring

theorem H_joint (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) (n : ℕ) :
    H (n+1) v w q r t =
      ∑ z : Record n, (joint v q r z)^t*(joint w q r (opposite z))^(1-t) := by
  unfold H
  rw [← (augment n).sum_comp (fun z => (F v q r z)^t*(F w q r (flip z))^(1-t)),
    ← erase_mask (fun z => (joint v q r z)^t*(joint w q r (opposite z))^(1-t))]
  refine sum_congr rfl ?_
  rintro ⟨a,z⟩ _
  rw [augment_flip,F_augment,F_augment]
  exact Match.scale_weight ht (by norm_num : (0:ℝ) ≤ 1/4) (joint_pos hv z).le
    (joint_pos hw (opposite z)).le

end
end RenewalQEC.Distance.Surface.Line
