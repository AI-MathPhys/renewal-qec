import RenewalQEC.GFactorLimit

/-! # G.4–G.5. Enumeration and bounded checks for sparse certificates -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

def allBelow (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => f i && a) n

theorem checked {f : ℕ → Bool} {n i : ℕ} (h : allBelow n f = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && allBelow n f) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · exact ha
    exact ih hb h'

def code (s : Symbol) : ℕ :=
  (if s.1 then 4 else 0) + (if s.2 1 then 2 else 0) + (if s.2 0 then 1 else 0)

def sym (i : ℕ) : Symbol :=
  (Nat.ble 4 i,![Nat.beq (Nat.mod i 2) 1,Nat.ble 2 (Nat.mod i 4)])

theorem code_lt (s : Symbol) : code s < 8 := by
  unfold code
  split_ifs <;> decide

theorem sym_code (s : Symbol) : sym (code s) = s := by
  revert s
  decide +kernel

theorem code_sym (i : Fin 8) : code (sym i) = i := by
  revert i
  decide +kernel

def symbols : Fin 8 ≃ Symbol where
  toFun i := sym i
  invFun s := ⟨code s,code_lt s⟩
  left_inv i := Fin.ext (code_sym i)
  right_inv := sym_code

theorem reverse_sym (i : Fin 8) :
    code (reverse (sym i)) = Nat.xor i 4 := by
  revert i
  decide +kernel

def sum4 (f : ℕ → ℕ) : ℕ :=
  Nat.add (Nat.add (f 0) (f 1)) (Nat.add (f 2) (f 3))

def sum8 (f : ℕ → ℕ) : ℕ :=
  Nat.add (sum4 f) (Nat.add (Nat.add (f 4) (f 5)) (Nat.add (f 6) (f 7)))

theorem sum_four (f : ℕ → ℕ) : sum4 f = ∑ i : Fin 4, f i := by
  simp [sum4,Fin.sum_univ_succ,Nat.add_eq,add_assoc]

theorem sum_eight (f : ℕ → ℕ) : sum8 f = ∑ i : Fin 8, f i := by
  simp [sum8,sum4,Fin.sum_univ_succ,Nat.add_eq,add_assoc]

def digit (w pool i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight pool (Nat.mul w i)) (Nat.sub (Nat.shiftLeft 1 w) 1)

structure Data where
  n : ℕ
  D : ℕ
  even : ℕ
  odd : ℕ
  x : ℕ → ℕ → ℕ
  dst : ℕ → ℕ → ℕ → ℕ
  wt : ℕ → ℕ → ℕ → ℕ

def Data.size (P : Data) := P.even + P.odd
def Data.bit (P : Data) (i : ℕ) := Nat.ble P.even i
def Data.first (P : Data) (b : Bool) := if b then P.even else 0


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
