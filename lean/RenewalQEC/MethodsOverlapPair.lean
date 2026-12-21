import RenewalQEC.DistancePatterns
import RenewalQEC.DistanceShared

/-! # F.3. The sharp factor of two in the finite overlap sandwich -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Overlap

theorem capped {I : Type*} [Fintype I] {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    {a : ℝ} (ha : 0 ≤ a) (h : a ≤ ∑ i, f i) : a ≤ ∑ i, min a (f i) := by
  by_cases H : ∀ i, f i ≤ a
  · simpa only [fun i => min_eq_right (H i)] using h
  push Not at H
  obtain ⟨i,hi⟩ := H
  exact (min_eq_left hi.le).symm.le.trans (Finset.single_le_sum
    (f := fun i => min a (f i)) (fun j _ => le_min ha (hf j)) (Finset.mem_univ i))

theorem cross_min {I J : Type*} [Fintype I] [Fintype J] {a : I → ℝ} {b : J → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    min (∑ i, a i) (∑ j, b j) ≤ ∑ i, ∑ j, min (a i) (b j) := by
  rcases le_total (∑ i, a i) (∑ j, b j) with h|h
  · rw [min_eq_left h]
    exact Finset.sum_le_sum fun i _ => capped hb (ha i)
      ((Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i)).trans h)
  · rw [min_eq_right h,Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    simpa only [min_comm (b j)] using capped ha (hb j)
      ((Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ j)).trans h)

variable {K n : ℕ} {P : Site K → ℝ}

def flip (u : Mask K) : (Fin (n+1) → Site K) ≃ (Fin (n+1) → Site K) :=
  Equiv.arrowCongr (Equiv.refl _) (flipSite u)

theorem opposite (u : Mask K) (x : Fin (n+1) → Site K) :
    clean (flip u x) = clean x ∧ label (flip u x) = !label x := by
  refine ⟨Prod.ext ?_ (constant_diff (fun i => (x i).1) u),rfl⟩
  funext i
  change ((! (x 0).2) ^^ (! (x i.succ).2)) = ((x 0).2 ^^ (x i.succ).2)
  simp

def lost (P : Site K → ℝ) (x : Fin (n+1) → Site K) :=
  chooseML P 0 n (clean x) ≠ label x

instance (P : Site K → ℝ) (x : Fin (n+1) → Site K) : Decidable (lost P x) := by
  unfold lost
  infer_instance

def debit (P : Site K → ℝ) (x : Fin (n+1) → Site K) (u : Mask K) :=
  if lost P x then min (iidMass P x) (iidMass (shifted P u) x) else 0

theorem twice (P : Site K → ℝ) (u : Mask K) (n : ℕ) :
    2 * (∑ x : Fin (n+1) → Site K, debit P x u) = overlap P (shifted P u) (n+1) := by
  rw [two_mul]
  conv_lhs => rhs; rw [← (flip (n := n) u).sum_comp (fun x => debit P x u)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : iidMass P (flip u x) = iidMass (shifted P u) x := rfl
  have h2 : iidMass (shifted P u) (flip u x) = iidMass P x := by
    refine Finset.prod_congr rfl fun i _ => ?_
    change P (flipSite u (flipSite u (x i))) = _
    simp [flipSite,mx_cancel]
  have hl : lost P (flip u x) ↔ ¬lost P x := by
    unfold lost
    rw [(opposite u x).1,(opposite u x).2]
    cases chooseML P 0 n (clean x) <;> cases label x <;> decide
  simp only [debit,hl,h1,h2,min_comm (iidMass (shifted P u) x)]
  split <;> simp_all

theorem cap_loss (hp : ∀ z, 0 ≤ P z) (x : Fin (n+1) → Site K) :
    (if chooseML P 0 n (clean x) = label x then 0 else iidMass P x) ≤
      ∑ u, debit P x u := by
  by_cases h : chooseML P 0 n (clean x) = label x
  · simp [debit,lost,h]
  have he : experiment P 0 n (clean x) (label x) ≤ experiment P 0 n (clean x) (!(label x)) :=
    le_of_not_gt fun hh => by
      cases hl : label x <;> simp [hl,chooseML] at h hh <;> linarith
  have ho := moved_score P x true
  simp only [Bool.true_xor] at ho
  rw [ho] at he
  have hu := moved_score P x false
  simp only [Bool.false_xor] at hu
  rw [hu] at he
  simp only [debit,lost,h,if_false,ne_eq,not_false_eq_true,if_true]
  apply capped (fun u => Finset.prod_nonneg fun _ _ => hp _) (Finset.prod_nonneg fun _ _ => hp _)
  have ht (u : Mask K) (z : Site K) : move u true z = flipSite u z := by simp [move,flipSite]
  simp only [ht] at he
  apply le_trans _ he
  apply le_trans _ (Finset.single_le_sum
    (fun u _ => Finset.prod_nonneg fun _ _ => hp _) (Finset.mem_univ (flat K false)))
  have Hz (m : Mask K) : mx (flat K false) m = m := by funext i; simp [flat,mx]
  simp [move,Hz]

theorem sandwich (hp : ∀ z, 0 ≤ P z) (n : ℕ) :
    (∀ u : Mask K, overlap P (shifted P u) (n+1) ≤ 2 * oracle P 0 n) ∧
    2 * oracle P 0 n ≤ ∑ u : Mask K, overlap P (shifted P u) (n+1) := by
  refine ⟨fun u => chain_floor P u ⟨le_rfl,zero_le_one⟩ n,?_⟩
  have h := (bayesRisk_le_risk (experiment P 0 n) (deterministicDecoder (chooseML P 0 n)))
  rw [decision_sum] at h
  apply (mul_le_mul_of_nonneg_left (h.trans
    (Finset.sum_le_sum fun x _ => cap_loss hp x)) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [Finset.sum_comm,Finset.mul_sum]
  exact (Finset.sum_congr rfl fun u _ => twice P u n).le

end Overlap
end
end RenewalQEC.Methods
