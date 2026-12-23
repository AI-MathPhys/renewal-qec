import RenewalQEC.GTiltAction

/-! # G.4–G.5. Enclose the true row by rescaling a common integer numerator -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

variable {P T : Data} {V W Q R m S : ℕ} {v w q r t : ℝ} {F G : ℕ → ℕ → ℕ}
variable (h : Ready P R) (g : Ready T R) (hp : Live P = true) (hg : Live T = true)
variable (hv : Valid v q (1/R)) (hw : Valid w q (1/R))
variable (hm : m ≤ 256) (hs : 10 < S) (hf : steps P m S F = true)
variable (hk : steps T (256-m) S G = true)

def input (P T : Data) (z : ℕ → ℕ → ℕ) (i : opp P T) : ℝ := z i.val.1 i.val.2

theorem entry_nn (P : Data) (F : ℕ → ℕ → ℕ) (S i s j : ℕ) :
    0 ≤ entry P F S i s j := by unfold entry; positivity

include h g hp hg hv hw hm hs hf hk

theorem enclose (z : ℕ → ℕ → ℕ) (i : opp P T) :
    (model h g hp hg hv hw).graph.step ((m:ℝ)/256) (input P T z) i ∈
      Set.Icc (scaled P T F G z S i.val.1 i.val.2)
        (scaled P T F G z (S-10) i.val.1 i.val.2) := by
  let X := normTable h hp
  let Y := normTable g hg
  let a := (m:ℝ)/256
  let f := fun j : Fin P.size × Fin T.size => (z j.1 j.2:ℝ)
  have he : (model h g hp hg hv hw).graph.step a (input P T z) i =
      action X Y a f i.val :=
    (pair_row (cover h hp hv) (cover g hg hw) f i).trans (action_eq f i.val)
  rw [he,scaled_eq,scaled_eq,action,rest hm]
  simp only [mul_sum,← mul_assoc]
  have hx (s j) := wt h hp hm hs hf i.val.1 s j
  have hy (s j) := wt g hg (Nat.sub_le 256 m) hs hk i.val.2 (reverse s) j
  constructor
  · refine sum_le_sum fun s _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hx s j).1 (hy s k).1
      (entry_nn _ _ _ _ _ _) ((entry_nn _ _ _ _ _ _).trans (hx s j).1)) (Nat.cast_nonneg _)
  refine sum_le_sum fun s _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hx s j).2 (hy s k).2
    ((entry_nn _ _ _ _ _ _).trans (hy s k).1) (entry_nn _ _ _ _ _ _)) (Nat.cast_nonneg _)


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
