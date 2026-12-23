import RenewalQEC.GJoinRoot

/-! # G.5. Affinity of a shifted segment on the augmented alphabet -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


def cost (v w q r : ℝ) (s : Word n) :=
  ∑ x, √(F v q r x*F w q r (flip (x-s)))

def trueCost (v w q r : ℝ) (s : Record n) :=
  ∑ x, √(joint v q r x*joint w q r (opposite (x-s)))

theorem cost_zero (hv : Valid v q r) (_hw : Valid w q r) (n : ℕ) :
    cost v w q r (0 : Word n) = H n v w q r (1/2) := by
  refine sum_congr rfl fun x _ => ?_
  rw [sub_zero,sqrt_mul (F_pos hv x).le,sqrt_eq_rpow,sqrt_eq_rpow,
    show (1:ℝ)-1/2 = 1/2 by norm_num]

theorem augment_sub (x y : Record n) (a b : Mask 2) :
    augment n (a,x) - augment n (b,y) = augment n (a-b,x-y) := by
  funext i
  refine Prod.ext rfl ?_
  cases i using Fin.cases <;> simp [augment]

theorem cost_augment (v w q r : ℝ) (s : Record n) (a : Mask 2) :
    cost v w q r (augment n (a,s)) = trueCost v w q r s := by
  unfold cost trueCost
  rw [← (augment n).sum_comp
    (fun x => √(F v q r x*F w q r (flip (x-augment n (a,s))))),
    ← erase_mask (fun x => √(joint v q r x*joint w q r (opposite (x-s))))]
  refine sum_congr rfl ?_
  rintro ⟨b,x⟩ _
  rw [augment_sub,augment_flip,F_augment,F_augment,mul_mul_mul_comm,← sq,
    sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4)]

theorem cost_le_one (hv : Valid v q r) (hw : Valid w q r) (s : Record n) :
    trueCost v w q r s ≤ 1 := by
  have hi : Function.Involutive (@opposite n) := by intro x; simp [opposite]
  have he : ∑ x, joint w q r (opposite (x-s)) = 1 :=
    (Equiv.sum_comp ((Equiv.subRight s).trans hi.toPerm) (joint w q r)).trans (joint_one n w q r)
  have h := cs_root (fun x => (joint_pos hv (n := n) x).le)
    (fun x => (joint_pos hw (opposite (x-s))).le)
  rw [joint_one,he,one_mul,sqrt_one] at h
  exact h

theorem append_sub (x s : Word n) (y d : Word k) :
    Fin.append x y - Fin.append s d = Fin.append (x-s) (y-d) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left,Fin.append_right]

theorem flip_segment (x s : Word (n+1)) (b d : Record k) (y u : Mask 2) :
    flip (segment x b y-segment s d u) = segment (flip (x-s)) (opposite (b-d)) (y-u) := by
  rw [segment,segment,append_sub,flip_append,augment_sub,augment_flip]; rfl

end
end RenewalQEC.Distance.Surface.Line
