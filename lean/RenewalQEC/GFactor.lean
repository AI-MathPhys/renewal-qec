import RenewalQEC.GCheckDemo

/-! # G.4–G.5. Independent tables of transitions on a single normalized vector -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor
noncomputable section
open Real Finset
open scoped Classical
variable {I J K H : Type} {v w q r t a : ℝ}

structure Table (I J : Type) where
  x : I → Vec
  next : I → Symbol → J → I
  scale : I → Symbol → ℝ
  prob : I → Symbol → J → ℝ
  nn : ∀ i u, 0 ≤ x i u
  pos : ∀ i s, 0 < scale i s
  mass : ∀ i s j, 0 ≤ prob i s j

variable (P : Table I J) (Q : Table K H)

def combine : Mesh (I × K) (J × H) where
  x i := P.x i.1
  y i := Q.x i.2
  orient _ := false
  dest i s j := (P.next i.1 s j.1,Q.next i.2 (reverse s) j.2)
  A i s := P.scale i.1 s
  B i s := Q.scale i.2 (reverse s)
  d i s j := P.prob i.1 s j.1*Q.prob i.2 (reverse s) j.2
  left _ _ := P.nn _ _
  right _ _ := Q.nn _ _
  posA _ _ := P.pos _ _
  posB _ _ := Q.pos _ _
  nn _ _ _ := mul_nonneg (P.mass _ _ _) (Q.mass _ _ _)

variable [Fintype J] [Fintype H]

structure Ordinary (v q r : ℝ) : Prop where
  one : ∀ i s, ∑ j, P.prob i s j = 1
  mean : ∀ i s u, forward v q r s (P.x i) u =
    P.scale i s * ∑ j, P.prob i s j * P.x (P.next i s j) u

def Powered (v q r : ℝ) : Prop :=
  ∀ i s u, √(forward v q r s (P.x i) u) =
    √(P.scale i s) * ∑ j, P.prob i s j * √(P.x (P.next i s j) u)

theorem ordinary (hp : Ordinary P v q r) (hq : Ordinary Q w q r) :
    (combine P Q).Ordinary v w q r := by
  constructor
  · intro i s u
    rw [Fintype.sum_prod_type]
    simp only [combine,← sum_mul,← mul_sum,hq.one,mul_one]
    exact hp.mean _ _ _
  intro i s u
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [combine,← sum_mul,hp.one,one_mul]
  exact hq.mean _ _ _

theorem powered (hp : Powered P v q r) (hq : Powered Q w q r) :
    (combine P Q).Powered v w q r := by
  intro i s u k
  simp only [combine,hp _ _ _,hq _ _ _,Fintype.sum_prod_type]
  rw [mul_mul_mul_comm,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [Surface.weight,show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow,← sqrt_eq_rpow]
  ring

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor
