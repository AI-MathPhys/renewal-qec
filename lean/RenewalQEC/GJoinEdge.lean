import RenewalQEC.GMixture

/-! # G.5. Disintegration of a joined line at one bridge mask -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


abbrev PairH (n k : ℕ) := Hidden (n+1) × Hidden (k+1)

def segment (a : Word (n+1)) (b : Record k) (y : Mask 2) :=
  Fin.append a (augment k (y,b))

def ends (q : ℝ) (z : PairH n k) (y : Mask 2) :=
  edge q y (z.1 (Fin.last n)) (z.2 0)

def pieces (v q r : ℝ) (a : Word (n+1)) (b : Record k) (z : PairH n k) :=
  weight v q r a z.1 * (4*weight v q r (augment k (flat 2 false,b)) z.2)

theorem pieces_nn (hv : Valid v q r) (a : Word (n+1)) (b : Record k) (z : PairH n k) :
    0 ≤ pieces v q r a b z :=
  mul_nonneg (weight_nn hv _ _) (mul_nonneg (by norm_num) (weight_nn hv _ _))

theorem pieces_total (v q r : ℝ) (a : Word (n+1)) (b : Record k) :
    ∑ z, pieces v q r a b z = F v q r a*joint v q r b := by
  rw [Fintype.sum_prod_type]
  simp only [pieces,← mul_sum,← sum_mul]
  rw [← F,← F,F_augment]
  ring

theorem dummy_weight (v q r : ℝ) (b : Record k) (y : Mask 2) (x : Hidden (k+1)) :
    weight v q r (augment k (y,b)) x = weight v q r (augment k (flat 2 false,b)) x := by
  refine prod_congr rfl fun i _ => ?_
  cases i using Fin.cases <;> simp [siteFactor,emission,augment]

theorem link_exact (q : ℝ) (a : Word (n+1)) (b : Record k) (z : PairH n k) (y : Mask 2) :
    (∏ i, link q a (augment k (y,b)) z.1 z.2 i) = 4*ends q z y := by
  rw [prod_eq_single_of_mem (0 : Fin (k+1)) (mem_univ _)]
  · rw [link,Fin.val_zero,if_pos rfl,emission,dif_neg (by simp)]
    have he : (⟨(Fin.natAdd (n+1) (0 : Fin (k+1))).val-1, by simp; omega⟩ :
        Fin (n+1+(k+1))) = Fin.castAdd (k+1) (Fin.last n) := Fin.ext (by simp)
    rw [he,Fin.append_left,Fin.append_right,Fin.append_right]
    simp [ends,augment]
  intro i _ hi
  exact if_neg (fun e => hi (Fin.ext e))

theorem disintegrate (v q r : ℝ) (a : Word (n+1)) (b : Record k) (y : Mask 2) :
    F v q r (segment a b y) = ∑ z, pieces v q r a b z * ends q z y := by
  unfold F segment
  rw [← (join (n+1) (k+1)).sum_comp (weight v q r (Fin.append a (augment k (y,b))))]
  refine sum_congr rfl fun z _ => ?_
  change weight v q r (Fin.append a (augment k (y,b))) (Fin.append z.1 z.2) = _
  rw [piece,link_exact,dummy_weight,pieces]
  ring

end
end RenewalQEC.Distance.Surface.Line
