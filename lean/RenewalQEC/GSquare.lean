import RenewalQEC.GPosterior
import RenewalQEC.MethodsPatchRecord

/-! # G.5. The localized square and the column involution

The row interface i groups columns by floor((j + i mod 2)/2). Even levels
leave a right singleton and odd levels a left singleton. Each output has
two noisy raw parity readings and one exact terminal parity. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m : ℕ}

abbrev Axis (m : ℕ) := Fin (2*m+1)
abbrev Pos (m : ℕ) := Axis m × Axis m
abbrev Gate (m : ℕ) := Fin (2*m) × Fin (m+1)
abbrev Early (m : ℕ) := Gate m × Fin 2
abbrev History (m : ℕ) := Pos m → Site 2
abbrev Trial (m : ℕ) := History m × (Early m → Bool)
abbrev Data (m : ℕ) := Gate m → Option (Fin 2) → Bool
abbrev Out (m : ℕ) := Data m × Bool

def center (m : ℕ) : Axis m := ⟨m,by omega⟩

def bucket (i : Fin (2*m)) (j : Axis m) : Fin (m+1) :=
  ⟨(j.val+i.val%2)/2,by omega⟩

theorem bucket_iff (i : Fin (2*m)) (j : Axis m) (k : Fin (m+1)) :
    bucket i j = k ↔ 2*k.val ≤ j.val+i.val%2 ∧ j.val+i.val%2 ≤ 2*k.val+1 := by
  rw [Fin.ext_iff]; unfold bucket; simp only; omega

def piece (x : Pos m → Bool) (g : Gate m) (i : Axis m) :=
  ∏ j : Axis m, if bucket g.1 j = g.2 then paritySign (x (i,j)) else 1

def checkSign (x : Pos m → Bool) (g : Gate m) :=
  piece x g g.1.castSucc * piece x g g.1.succ

def observedBits (s : Trial m) (g : Gate m) : Option (Fin 2) → Bool
  | none => encode (checkSign (fun u => (s.1 u).2) g)
  | some t => encode (checkSign (fun u => (s.1 u).1 t) g * paritySign (s.2 (g,t)))

def topBit (x : Pos m → Bool) := encode (∏ j : Axis m, paritySign (x (0,j)))

def outcome (s : Trial m) : Out m := (observedBits s,topBit (fun u => (s.1 u).2))
def opposite (o : Out m) : Out m := (o.1,!o.2)
def swapLast (z : Site 2) : Site 2 := (z.1,!z.2)
def change (s : Trial m) : Trial m :=
  (fun u => if u.2 = center m then swapLast (s.1 u) else s.1 u,s.2)

theorem change_twice : Function.Involutive (@change m) := by
  intro s
  refine Prod.ext (funext fun u => ?_) rfl
  by_cases h : u.2 = center m <;> simp [change,h,swapLast]

def switch (x : Pos m → Bool) (u : Pos m) :=
  if u.2 = center m then !x u else x u

theorem switched (x : Pos m → Bool) (i j : Axis m) :
    paritySign (switch x (i,j)) =
      paritySign (x (i,j)) * (if j = center m then -1 else 1) := by
  by_cases h : j = center m
  · subst j
    cases he : x (i,center m) <;> simp [switch,he,paritySign]
  · simp [switch,h]

theorem piece_switch (x : Pos m → Bool) (g : Gate m) (i : Axis m) :
    piece (switch x) g i =
      piece x g i * (if bucket g.1 (center m) = g.2 then -1 else 1) := by
  let a : ℝ := if bucket g.1 (center m) = g.2 then -1 else 1
  have eq (j : Axis m) :
      (if bucket g.1 j = g.2 then paritySign (switch x (i,j)) else 1) =
      (if bucket g.1 j = g.2 then paritySign (x (i,j)) else 1) *
        (if j = center m then a else 1) := by
    rw [switched]
    by_cases hj : j = center m
    · subst j
      unfold a
      split <;> simp
    · simp [hj]
  simp only [piece,eq,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,a]

theorem check_switch (x : Pos m → Bool) (g : Gate m) :
    checkSign (switch x) g = checkSign x g := by
  rw [checkSign,piece_switch,piece_switch,checkSign]
  split <;> ring

theorem top_switch (x : Pos m → Bool) : topBit (switch x) = !topBit x := by
  have h := Methods.Patch.norm (fun j : Axis m => x (0,j))
  unfold topBit
  simp only [switched,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  rcases sq_eq_one_iff.mp h with he | he <;> norm_num [he,encode]

theorem changed_outcome (s : Trial m) : outcome (change s) = opposite (outcome s) := by
  have he : (fun u => ((change s).1 u).2) = switch (fun u => (s.1 u).2) := by
    funext u
    by_cases h : u.2 = center m <;> simp [change,h,switch,swapLast]
  have ht (t : Fin 2) : (fun u => ((change s).1 u).1 t) = fun u => (s.1 u).1 t := by
    funext u
    by_cases h : u.2 = center m <;> simp [change,h,swapLast]
  unfold opposite outcome
  refine Prod.ext (funext fun g => funext fun t => ?_) ?_
  · cases t <;> simp only [observedBits,he,ht,check_switch]
    rfl
  · simp only [he,top_switch]

end
end RenewalQEC.Distance.Surface.Square
