import RenewalQEC.DistanceAxisBound

/-! # F.3. Matched Markov decoding on the endpoint alphabet -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


def zipEnds (x y : BitVecAt m) : EdgeVec m := fun i => (x i,y i)

def zipEquiv (m : ℕ) : BitVecAt m × BitVecAt m ≃ EdgeVec m where
  toFun z := zipEnds z.1 z.2
  invFun z := (Prod.fst ∘ z,Prod.snd ∘ z)
  left_inv _ := rfl
  right_inv _ := rfl

def majorBit (x : BitVecAt m) : Bool := decide (m < (bits x).card)
def inverted (x : BitVecAt m) : BitVecAt m := fun i => !x i

def bitWeight (h p : ℝ) (x : BitVecAt m) := ∏ i, bitMass h p (x i)

theorem bit_order {h : ℝ} (hp : 0 < p) (hh : p < h) (x : BitVecAt m) :
    if majorBit x then bitWeight h p x < bitWeight h p (inverted x)
    else bitWeight h p (inverted x) < bitWeight h p x := by
  have hx : (bits x).card ≤ 2*m+1 := by simpa using (bits x).card_le_univ
  rw [bitWeight,bitWeight,bits_product,bits_product]
  have hi : (bits (inverted x)).card = 2*m+1-(bits x).card := bits_not x
  simp only [majorBit,decide_eq_true_eq,hi,Nat.sub_sub_self hx,bitMass,
    Bool.false_eq_true,↓reduceIte]
  split
  · rw [mul_comm (p^_)]
    apply Law.pow_gap hp hh; omega
  · rw [mul_comm (p^_)]
    apply Law.pow_gap hp hh; omega

theorem constant_bit (b : Bool) : majorBit (fun _ : Places m => b) = b := by
  cases b <;> simp [majorBit,bits]
  omega

namespace Law
variable (P : Law K m p) {h : ℝ}

theorem factored (hh : p < h) (he : P.prob = markov K h p) (x y : BitVecAt m) :
    P.edgeWeight (zipEnds x y) = bitWeight h p x * bitWeight h p y / (h+p)^(2*m+1) := by
  have hv (i : Places m) :
      edgePair P.a P.b P.c (zipEnds x y i) =
      bitMass h p (x i) * bitMass h p (y i) / (h+p) := by
    rw [← P.edge_site,he,markov_boundary P.posK P.hp hh]
    rfl
  simp only [edgeWeight,hv,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,bitWeight]

theorem markov_decision (hh : p < h) (he : P.prob = markov K h p) (x y : BitVecAt m) :
    let w := boundaryHist K (zipEnds x y)
    P.opt (clean w) ≠ label w ↔ majorBit x ≠ majorBit y := by
  let z := zipEnds x y
  let w := boundaryHist K z
  change P.opt (clean w) ≠ label w ↔ _
  by_cases hn : ∃ a, ∀ i, z i = a
  · obtain ⟨⟨a,b⟩,ha⟩ := hn
    have hx : x = fun _ => a := funext fun i => congrArg Prod.fst (ha i)
    have hy : y = fun _ => b := funext fun i => congrArg Prod.snd (ha i)
    have hw : w = fun _ => boundaryWord K (a,b) := funext fun i => congrArg (boundaryWord K) (ha i)
    rw [hw,P.constant_opt,hx,hy,constant_bit,constant_bit]
    change false ≠ (a ^^ b) ↔ a ≠ b
    cases a <;> cases b <;> decide
  have h0 : 0 < (h+p)^(2*m+1) := pow_pos (add_pos (P.hp.trans hh) P.hp) _
  have hm : P.tab (clean w) (label w) - P.tab (clean w) (!label w) =
      (bitWeight h p x - bitWeight h p (inverted x)) *
      (bitWeight h p y - bitWeight h p (inverted y)) / (h+p)^(2*m+1) := by
    unfold w
    rw [P.edge_same z hn,P.edge_flip z (fun ⟨a,ha⟩ => hn ⟨(a,a),ha⟩),
      show jointFlip ∘ z = zipEnds (inverted x) (inverted y) from rfl,
      show toggle true ∘ z = zipEnds (inverted x) y from rfl,
      show toggle false ∘ z = zipEnds x (inverted y) from rfl]
    unfold z
    rw [P.factored hh he,P.factored hh he,P.factored hh he,P.factored hh he]
    ring
  have gx := bit_order P.hp hh x
  have gy := bit_order P.hp hh y
  cases ex : majorBit x <;> cases ey : majorBit y <;> rw [ex] at gx <;> rw [ey] at gy <;>
    simp only [Bool.false_eq_true,↓reduceIte] at gx gy
  · have hd := sub_pos.mp (lt_of_lt_of_eq (div_pos (mul_pos (sub_pos.mpr gx) (sub_pos.mpr gy)) h0) hm.symm)
    simp [P.opt_right w hd]
  · have hd := sub_neg.mp (lt_of_eq_of_lt hm (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr gx) (sub_neg.mpr gy)) h0))
    simp [P.opt_wrong w hd]
  · have hd := sub_neg.mp (lt_of_eq_of_lt hm (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr gx) (sub_pos.mpr gy)) h0))
    simp [P.opt_wrong w hd]
  · have hd := sub_pos.mp (lt_of_lt_of_eq (div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr gx)
      (sub_neg.mpr gy)) h0) hm.symm)
    simp [P.opt_right w hd]

end Law

end
end RenewalQEC.Distance
