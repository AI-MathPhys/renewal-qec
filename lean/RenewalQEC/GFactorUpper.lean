import RenewalQEC.GFactorLoose

/-! # G.4–G.5. Rounded upper tables need only dominate the square-root vector -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor
noncomputable section
open Real Finset
open scoped Classical
variable {I J K H : Type} {v w q r t a : ℝ}

variable {P : Table I J} {Q : Table K H} {e : I → Bool} {f : K → Bool}
variable [Fintype J] [Fintype H]
variable {x y : Vec} {X : J → Vec} {Y : H → Vec} {d : J → ℝ} {g : H → ℝ}

theorem above (hv : Valid v q r) (hw : Valid w q r)
    (hd : ∀ i, 0 ≤ d i) (hg : ∀ j, 0 ≤ g j)
    (hx : ∀ i u, 0 ≤ X i u) (hy : ∀ j u, 0 ≤ Y j u)
    (hx' : ∀ u, 0 ≤ x u) (hy' : ∀ u, 0 ≤ y u)
    (hl : ∀ u, x u ≤ (rootAvg d X u)^2)
    (hr : ∀ u, y u ≤ (rootAvg g Y u)^2) (n : ℕ) :
    value n v w q r (1/2) x y ≤
      ∑ i, ∑ j, d i*g j*value n v w q r (1/2) (X i) (Y j) := by
  let c := fun z : J × H => d z.1*g z.2
  have hc (z) : 0 ≤ c z := mul_nonneg (hd _) (hg _)
  let f := fun u => (rootAvg d X u)^2
  let k := fun u => (rootAvg g Y u)^2
  have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
  refine (value_mono hv hw ht n hx' hy' hl hr).trans ?_
  have he (u k') : √(f u)*√(k k') = ∑ z, c z * (√(X z.1 u)*√(Y z.2 k')) := by
    rw [sqrt_sq (root_nn hd X u),sqrt_sq (root_nn hg Y k'),Fintype.sum_prod_type]
    unfold rootAvg
    rw [sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  have h := interpolate_upper hv hw hc (fun u => sq_nonneg _) (fun u => sq_nonneg _)
    (fun z => hx z.1) (fun z => hy z.2) he n
  rw [Fintype.sum_prod_type] at h
  exact h

def Minor (P : Table I J) (v q r : ℝ) : Prop :=
  ∀ i s u, (∑ j, P.prob i s j)*avg (P.prob i s) (fun j => P.x (P.next i s j)) u ≤
    forward v q r s (P.x i) u

def Major (P : Table I J) (v q r : ℝ) : Prop :=
  ∀ i s u, forward v q r s (P.x i) u ≤
    (rootAvg (P.prob i s) (fun j => P.x (P.next i s j)) u)^2

def applyPair (P : Table I J) (Q : Table K H) (z : I × K → ℝ) (i : I × K) :=
  ∑ s, ∑ j, ∑ k, P.prob i.1 s j * Q.prob i.2 (reverse s) k *
      z (P.next i.1 s j,Q.next i.2 (reverse s) k)

def exactValue (P : Table I J) (Q : Table K H) (v w q r : ℝ) (n : ℕ) (i : I × K) :=
  value n v w q r (1/2) (P.x i.1) (Q.x i.2)

theorem next_lower (hv : Valid v q r) (hw : Valid w q r)
    (h1 : Minor P v q r) (h2 : Minor Q w q r) (n : ℕ) (i : I × K) :
    applyPair P Q (exactValue P Q v w q r n) i ≤ exactValue P Q v w q r (n+1) i := by
  rw [exactValue,value_next]
  exact sum_le_sum fun s _ => below hv hw (P.mass _ _) (Q.mass _ _)
    (fun j => P.nn _) (fun k => Q.nn _) (h1 _ s) (h2 _ (reverse s)) n

theorem next_upper (hv : Valid v q r) (hw : Valid w q r)
    (h1 : Major P v q r) (h2 : Major Q w q r) (n : ℕ) (i : I × K) :
    exactValue P Q v w q r (n+1) i ≤ applyPair P Q (exactValue P Q v w q r n) i := by
  rw [exactValue,value_next]
  exact sum_le_sum fun s _ => above hv hw (P.mass _ _) (Q.mass _ _)
    (fun j => P.nn _) (fun k => Q.nn _)
    (forward_nn hv _ (P.nn _)) (forward_nn hw _ (Q.nn _)) (h1 _ s) (h2 _ (reverse s)) n

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor
