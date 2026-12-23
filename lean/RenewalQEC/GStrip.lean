import RenewalQEC.GSquareTransition

/-! # G.5. A widening contiguous strip in the physical square -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

/-- The central column is included. Either side may have zero extra columns. -/
structure Region (m : ℕ) where
  a : ℕ
  b : ℕ
  left : a ≤ m
  right : b ≤ m

def width (s : Region m) := s.a+s.b+1
def inside (s : Region m) (j : Axis m) := m-s.a ≤ j.val ∧ j.val ≤ m+s.b
def pairs (s : Region m) := (s.a+s.b)/4-1
def start (s : Region m) := if s.b ≤ s.a then (m-s.a+1)/2 else (m+2)/2

theorem fit (s : Region m) (i : Fin (pairs s)) (c : Fin 2) :
    let j := 2*(start s+i.val)+c.val
    j < 2*m+1 ∧ m-s.a ≤ j ∧ j ≤ m+s.b ∧ j ≠ m := by
  have ha := s.left
  have hb := s.right
  have hi : i.val < (s.a+s.b)/4-1 := i.isLt
  unfold start
  split <;> dsimp <;> omega

def pairCol (s : Region m) (i : Fin (pairs s)) : Fin m :=
  ⟨start s+i.val,by have h := (fit s i 1).1; simp only [Fin.val_one] at h; omega⟩

def size (s : Region m) := m * pairs s
def index (s : Region m) (j : Fin (size s)) : Fin m × Fin m :=
  let t : Fin m × Fin (pairs s) := finProdFinEquiv.symm j
  (t.1,pairCol s t.2)

def point (s : Region m) (z : Fin (size s) × (Fin 2 × Fin 2)) : Pos m :=
  checkerboard m (index s z.1,z.2)

theorem distinct (s : Region m) : Function.Injective (point s) := by
  intro x y h
  have he := checkerboard_injective m h
  refine Prod.ext ?_ (congrArg (fun z : (Fin m × Fin m) × (Fin 2 × Fin 2) => z.2) he)
  apply (finProdFinEquiv (m := m) (n := pairs s)).symm.injective
  have hh : index s x.1 = index s y.1 := congrArg Prod.fst he
  refine Prod.ext (congrArg (fun z : Fin m × Fin m => z.1) hh) (Fin.ext ?_)
  exact Nat.add_left_cancel (congrArg (fun z : Fin m × Fin m => z.2.val) hh)

theorem in_strip (s : Region m) (z : Fin (size s) × (Fin 2 × Fin 2)) :
    inside s (point s z).2 ∧ (point s z).2 ≠ center m := by
  let t : Fin m × Fin (pairs s) := finProdFinEquiv.symm z.1
  have h := (fit s t.2 z.2.2).2
  exact ⟨⟨h.1,h.2.1⟩,fun e => h.2.2 (congrArg Fin.val e)⟩

theorem enough (s : Region m) (hm : 1 ≤ m) (hw : 16 ≤ width s) :
    (2*m+1)*width s ≤ 24*size s := by
  have hc : width s ≤ 8*pairs s := by unfold width pairs at *; omega
  have h := Nat.mul_le_mul (show 2*m+1 ≤ 3*m by omega) hc
  unfold size
  exact h.trans_eq (by ring)

end
end RenewalQEC.Distance.Surface.Square.Strip
