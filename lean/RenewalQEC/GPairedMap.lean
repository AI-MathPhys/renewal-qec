import RenewalQEC.GPairedExperiment

/-! # G.3. Two injective maps of paired words to calibration and deployment -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

variable {m : ℕ} {v : ℝ}

abbrev Input (m : ℕ) := Pattern 2 m × Pattern 2 m
abbrev Trial (m : ℕ) := Fin (2*m+1) → Pair
abbrev Policy (m : ℕ) := Pattern 2 m → Rule 2 m

def shift (s : Bool) (i : Boundary) := if s then toggle true i else i

def embed (s : Bool) (x : Trial m) : Input m :=
  (fun i => letter (x i).2,boundaryHist 2 (fun i => shift s (x i).1))

theorem shift_inj (s : Bool) : Function.Injective (shift s) := by
  cases s
  · exact Function.injective_id
  · exact (show Function.Involutive (toggle true) from Law.twice true).injective

theorem embed_inj (s : Bool) : Function.Injective (embed (m := m) s) := by
  intro x y he
  have h := boundary_inj (m := m) (by decide : 0 < 2) (congrArg Prod.snd he)
  exact funext fun i => Prod.ext (shift_inj s (congrFun h i))
    (letter_inj (congrFun (congrArg Prod.fst he) i))

theorem contrast (x : Trial m) :
    (embed true x).1 = (embed false x).1 ∧
    clean (embed true x).2 = clean (embed false x).2 ∧
    label (embed true x).2 = !label (embed false x).2 := by
  refine ⟨rfl,?_⟩
  have he : Methods.Overlap.flip (flat 2 true) (embed false x).2 = (embed true x).2 :=
    funext fun i => Law.flip_boundary 2 true (x i).1
  rw [← he]
  exact Methods.Overlap.opposite _ _

def charge (δ : Policy m) (v : ℝ) (i : Input m) :=
  iidMass (law v) i.1 *
    (iidMass (law v) i.2 * (1-(δ i.1).prob (clean i.2) (label i.2)))

def loss (δ : Policy m) (s : Bool) (x : Trial m) :=
  1-(δ (embed s x).1).prob (clean (embed s x).2) (label (embed s x).2)

theorem loss_nn (δ : Policy m) (y : Input m) :
    0 ≤ 1-(δ y.1).prob (clean y.2) (label y.2) :=
  sub_nonneg.mpr ((single_le_sum (s := univ) (f := (δ y.1).prob (clean y.2))
    (fun i _ => (δ y.1).nonneg _ i) (mem_univ _)).trans_eq ((δ y.1).sum_one _))

theorem loss_total (δ : Policy m) (x : Trial m) : loss δ false x + loss δ true x = 1 := by
  obtain ⟨h,g,k⟩ := contrast x
  unfold loss
  rw [h,g,k]
  have he := (δ (embed false x).1).sum_one (clean (embed false x).2)
  rw [Fintype.sum_bool] at he
  cases label (embed false x).2 <;> simp only [Bool.not_true,Bool.not_false] <;> linarith

theorem charge_nn (δ : Policy m) (hv : v ∈ J) (y : Input m) : 0 ≤ charge δ v y :=
  mul_nonneg (prod_nonneg fun _ _ => TwoRecords.nn hv _)
    (mul_nonneg (prod_nonneg fun _ _ => TwoRecords.nn hv _) (loss_nn δ y))

theorem charge_sum (δ : Policy m) (s : Bool) (hv : v ∈ J) :
    (∑ x, charge δ v (embed s x)) ≤
      ∑ i, iidMass (law v) i * risk (table 2 m 0.03 v) (δ i) := by
  let e : Trial m ↪ Input m := ⟨embed s,embed_inj s⟩
  refine le_trans (b := ∑ y, charge δ v y) ?_ ?_
  · have h := sum_le_sum_of_subset_of_nonneg (f := charge δ v)
      (subset_univ (univ.map e)) (fun i _ _ => charge_nn δ hv i)
    rw [sum_map] at h
    exact h
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [table,randomized_sum,mul_sum]
  exact le_rfl

end
end RenewalQEC.Distance.OneRecord.Paired
