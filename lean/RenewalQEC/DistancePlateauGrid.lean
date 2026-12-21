import RenewalQEC.DistancePlateauBounds

/-! # Supplement A. Kernel-checked finite table of competing classes

The four values of a mask and the two parity labels enumerate the
entire experiment. The checks below use only natural numbers. The
acceptance predicate requires a finite path bound for the proposed
loser and a lower bound on the opposite mass.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau


def maskOf (a : Fin 4) : Mask 2 := fun i => if i = 0 then a.val % 2 == 1 else decide (2 ≤ a.val)

def indexOf (x : Mask 2) : Fin 4 :=
  ⟨(x 0).toNat + 2 * (x 1).toNat,by cases x 0 <;> cases x 1 <;> decide⟩

def masks : Fin 4 ≃ Mask 2 where
  toFun := maskOf
  invFun := indexOf
  left_inv := by decide
  right_inv x := by
    funext i
    have a : ∀ u v : Bool, (u.toNat+2*v.toNat)%2 == 1 ↔ u := by decide
    have b : ∀ u v : Bool, 2 ≤ u.toNat+2*v.toNat ↔ v := by decide
    fin_cases i <;> apply Bool.eq_iff_iff.mpr
    · exact a _ _
    · exact decide_eq_true_iff.trans (b _ _)

abbrev Code := Fin 4 × Fin 4 × Fin 4

def pathOf : Code ≃ Path where
  toFun t := ![masks t.1,masks t.2.1,masks t.2.2]
  invFun x := (masks.symm (x 0),masks.symm (x 1),masks.symm (x 2))
  left_inv t := by simp
  right_inv x := by funext i; fin_cases i <;> simp

def obsOf : Code ≃ Obs where
  toFun t := (masks t.1,![masks t.2.1,masks t.2.2])
  invFun y := (masks.symm y.1,masks.symm (y.2 0),masks.symm (y.2 1))
  left_inv t := by simp
  right_inv x := by
    simp; refine Prod.ext rfl ?_; funext i; fin_cases i <;> simp

def quad (f : Fin 4 → ℕ) := f 0 + f 1 + f 2 + f 3

def grid (f : Code → ℕ) := quad fun i => quad fun j => quad fun k => f (i,j,k)

theorem grid_sum (f : Code → ℕ) : grid f = ∑ i, f i := by
  simp [grid,quad,Fintype.sum_prod_type,Fin.sum_univ_succ,add_assoc]

def counts (y : Obs) (b : Bool) (w : ℕ) :=
  (grid (fun z => lo w y b (pathOf z)),grid (fun z => cap w y b (pathOf z)))

theorem counts_exact (y : Obs) (b : Bool) (w : ℕ) :
    counts y b w = (rowLo w y b,rowCap w y b) := by
  rw [counts,grid_sum,grid_sum,pathOf.sum_comp (lo w y b),pathOf.sum_comp (cap w y b)]
  rfl

def usable (u : ℕ × ℕ) := decide (u.2 < 4096)

def wins (u v : ℕ × ℕ) (a b : ℕ) :=
  (usable u && usable v && decide (u.1 = a ∧ v.1 = b))

def below (u v : ℕ × ℕ) (a b : ℕ) := decide (a ≤ u.1 ∧ b ≤ v.1)

def check (t : Code) (a b : ℕ) (splitRow : Bool) :=
  let f := counts (obsOf t) false 0
  let g := counts (obsOf t) false 3
  let h := counts (obsOf t) true 0
  let k := counts (obsOf t) true 3
  if splitRow then
    (wins f g 64 4 && wins h k 0 24) || (wins h k 64 4 && wins f g 0 24)
  else (wins f g a b && below h k a b) || (wins h k a b && below f g a b)

inductive Group where
  | empty | edge | middle | split | collision
  deriving DecidableEq

def group (t : Code) : Group :=
  match t with
  | (1,0,0) => .edge
  | (1,0,2) => .collision
  | (1,0,3) => .split
  | (1,2,0) => .collision
  | (1,2,2) => .middle
  | (1,2,3) => .collision
  | (1,3,0) => .split
  | (1,3,2) => .collision
  | (1,3,3) => .edge
  | (2,0,0) => .edge
  | (2,0,2) => .middle
  | (2,0,3) => .edge
  | (2,1,2) => .collision
  | (2,1,3) => .collision
  | (2,2,0) => .collision
  | (2,2,2) => .collision
  | (2,3,0) => .split
  | (2,3,3) => .split
  | (3,0,0) => .edge
  | (3,0,2) => .collision
  | (3,0,3) => .split
  | (3,2,0) => .middle
  | (3,2,1) => .collision
  | (3,2,2) => .collision
  | (3,3,0) => .edge
  | (3,3,1) => .collision
  | (3,3,3) => .split
  | _ => .empty

def verified (t : Code) : Bool :=
  match group t with
  | .empty => check t 0 0 false
  | .edge => check t 64 4 false
  | .middle => check t 64 64 false
  | .split => check t 0 4 true
  | .collision => check t 64 16 false

set_option maxHeartbeats 2000000 in
theorem block0 : ∀ j k : Fin 4, verified (0,j,k) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block1 : ∀ j k : Fin 4, verified (1,j,k) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block2 : ∀ j k : Fin 4, verified (2,j,k) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block3 : ∀ j k : Fin 4, verified (3,j,k) = true := by decide +kernel

theorem all_records (t : Code) : verified t = true := by
  rcases t with ⟨i,j,k⟩
  fin_cases i
  · exact block0 _ _
  · exact block1 _ _
  · exact block2 _ _
  · exact block3 _ _

def countGroup (g : Group) := grid fun t => if group t = g then 1 else 0

theorem group_counts :
    countGroup .empty = 37 ∧ countGroup .edge = 6 ∧ countGroup .middle = 3 ∧
    countGroup .split = 6 ∧ countGroup .collision = 12 := by decide +kernel

end Plateau

end
end RenewalQEC.Distance
