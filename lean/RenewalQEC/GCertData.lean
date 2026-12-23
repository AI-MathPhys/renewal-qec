import RenewalQEC.GCertRange

/-! # G.4–G.5. Decode the physical points and the finite transition tables -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

def active (R : ℕ) (b : Bool) (k : ℕ) :=
  Nat.ble 1 R || b || !(Nat.beq k 1)

theorem active_iff (R : ℕ) (b : Bool) (j : Fin 3) :
    active R b j = true ↔ Active (1/(R:ℝ)) b j := by
  have h : 0 < 1/(R:ℝ) ↔ 1 ≤ R := by
    rw [one_div,inv_pos,Nat.cast_pos]
    exact Iff.rfl
  simp only [active,Active,h,Bool.or_eq_true,Nat.ble_eq,Bool.not_eq_true',
    or_assoc]
  fin_cases j <;> simp [Nat.beq]

variable (P : Data) (R : ℕ)

def nodeOK (i : ℕ) :=
  (Nat.beq (P.x i 0) P.n || Nat.beq (P.x i 1) P.n || Nat.beq (P.x i 2) P.n) &&
  allBelow 3 fun j => Nat.ble (P.x i j) (if active R (P.bit i) j then P.n else 0)

def startsOK (b : Bool) :=
  allBelow 3 fun j =>
    Nat.beq (P.x (P.first b) j) (if active R b j then P.n else 0)

def linksOK (i s : ℕ) :=
  allBelow 4 fun j =>
    Nat.ble (Nat.succ (P.dst i s j)) P.size &&
    (P.bit (P.dst i s j) == (sym s).1)

structure Ready : Prop where
  hn : 0 < P.n
  hd : 0 < P.D
  he : 0 < P.even
  ho : 0 < P.odd
  left : startsOK P R false = true
  right : startsOK P R true = true
  points : allBelow P.size (nodeOK P R) = true
  links : allBelow P.size (fun i => allBelow 8 (linksOK P i)) = true

variable {P R} (h : Ready P R)

theorem Ready.limit (i : Fin P.size) (j : Fin 3) (h : Ready P R) :
    P.x i j ≤ if active R (P.bit i) j then P.n else 0 := by
  have hh := checked h.points i.isLt
  unfold nodeOK at hh
  have ha := (Bool.and_eq_true _ _ |>.mp hh).2
  have ht := checked ha j.isLt
  exact Nat.ble_eq.mp ht

def point (i : Fin P.size) : Point P.n := fun j =>
  ⟨P.x i j,Nat.lt_succ_of_le ((h.limit i j).trans (by split <;> simp))⟩

include h
theorem good (i : Fin P.size) : Good (1/(R:ℝ)) (P.bit i) (point h i) := by
  constructor
  · have hh := checked h.points i.isLt
    simp only [nodeOK,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at hh
    rcases hh.1 with (a|a)|a
    · exact ⟨0,Fin.ext a⟩
    · exact ⟨1,Fin.ext a⟩
    exact ⟨2,Fin.ext a⟩
  intro j hj
  have hh := h.limit i j
  rw [if_neg (mt (active_iff R _ j).mp hj)] at hh
  exact Fin.ext (Nat.eq_zero_of_le_zero hh)

theorem link (i : Fin P.size) (s : Symbol) (j : Fin 4) :
    P.dst i (code s) j < P.size ∧ P.bit (P.dst i (code s) j) = s.1 := by
  have h1 := checked h.links i.isLt
  have h2 := checked h1 (code_lt s)
  unfold linksOK at h2
  have hh := checked h2 j.isLt
  simp only [Bool.and_eq_true,Nat.ble_eq,beq_iff_eq,sym_code] at hh
  exact hh

def table : Table (Fin P.size) (Fin 4) where
  x i := vector (point h i)
  next i s j := ⟨P.dst i (code s) j,(link h i s j).1⟩
  scale _ _ := 1
  prob i s j := P.wt i (code s) j / (P.D:ℝ)
  nn _ := vector_nn _
  pos _ _ := one_pos
  mass _ _ _ := by positivity

theorem first (b : Bool) : P.first b < P.size ∧ P.bit (P.first b) = b := by
  have he := h.he
  have ho := h.ho
  have hb : Nat.ble P.even 0 = false := Bool.eq_false_iff.mpr (by simp only [ne_eq,Nat.ble_eq];omega)
  cases b <;> simp [Data.first,Data.size,Data.bit,Nat.ble_eq,hb] <;> omega

theorem covers {v q : ℝ} (hv : Valid v q (1/R)) :
    Covers (table h) (fun i => P.bit i) v (1/R) := by
  refine ⟨fun i => vector_le h.hn hv ⟨_,good h i⟩,
    fun i => vector_mass h.hn ⟨_,good h i⟩,fun i s j _ => (link h i s j).2,?_⟩
  intro b
  refine ⟨⟨P.first b,(first h b).1⟩,(first h b).2,?_⟩
  rw [← unit_eq h.hn hv]
  apply congrArg vector
  funext j
  apply Fin.ext
  have hb : startsOK P R b = true := by cases b; exact h.left; exact h.right
  have he := checked hb j.isLt
  simp only [Nat.beq_eq,active_iff] at he
  simpa only [point,unitPoint,apply_ite Fin.val,Fin.val_last,Fin.val_zero] using he


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
