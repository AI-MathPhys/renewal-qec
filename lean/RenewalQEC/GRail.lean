import RenewalQEC.GPlan

/-! # G.5. Alternating forward and reversed copies on consecutive rows -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
open scoped Classical
variable {m M : ℕ} {c : Choice m}

structure Rail (c : Choice m) (M : ℕ) where
  fits : m ≤ M
  n : ℕ
  span : c.1.1.val + n = c.1.2.val + 1
  pos : 0 < n
  start : ℕ
  phase : aligned m M c.1.1.val start
  pairs : ℕ
  many : 0 < pairs
  room : start + (2*pairs)*n ≤ 2*M+1

namespace Rail
variable (R : Rail c M)

abbrev Count := Fin (2*R.pairs)
abbrev Slot := R.Count × Fin R.n
def finish := R.start + (2*R.pairs)*R.n
def index (z : R.Slot) := R.start + z.1.val*R.n + z.2.val

theorem band (z : R.Slot) : R.start ≤ R.index z ∧ R.index z < R.finish := by
  have ht := Nat.mul_le_mul_right R.n z.1.isLt
  rw [Nat.succ_mul] at ht
  unfold index finish
  omega

theorem index_inj : Function.Injective R.index := by
  rintro ⟨i,j⟩ ⟨l,k⟩ he
  simp only [index] at he
  rcases lt_trichotomy i.val l.val with h|h|h
  · have hh := Nat.mul_le_mul_right R.n h
    rw [Nat.succ_mul] at hh
    omega
  · rw [h] at he
    exact Prod.ext (Fin.ext h) (Fin.ext (Nat.add_left_cancel he))
  have hh := Nat.mul_le_mul_right R.n h
  rw [Nat.succ_mul] at hh
  omega

theorem cover {a : ℕ} (hl : R.start ≤ a) (hr : a < R.finish) :
    ∃ z : R.Slot, R.index z = a := by
  have hp := R.pos
  have hj : (a-R.start)/R.n < 2*R.pairs := by
    rw [Nat.div_lt_iff_lt_mul hp]
    unfold finish at hr
    omega
  refine ⟨(⟨_,hj⟩,⟨(a-R.start)%R.n,Nat.mod_lt _ hp⟩),?_⟩
  simp only [index]
  rw [add_assoc,Nat.mul_comm ((a-R.start)/R.n),Nat.div_add_mod, Nat.add_sub_of_le hl]

def sample (z : R.Slot) : Axis m :=
  ⟨if z.1.val%2 = 0 then c.1.1.val + z.2.val else c.1.2.val - z.2.val,by
    have := R.span
    split <;> omega⟩

def select (a : Axis M) := (locate R.index a.val).map (fun z => (z.1,R.sample z))

def contact (z : R.Slot) : Option (R.Count × Fin (2*m)) :=
  if h : z.2.val+1 < R.n then
    some (z.1,⟨if z.1.val%2 = 0 then c.1.1.val + z.2.val else c.1.2.val-(z.2.val+1),by
      have := R.span
      split <;> omega⟩)
  else none

def read (j : Fin (2*M)) := (locate R.index j.val).bind R.contact

def markEdge (j : Fin (2*M)) := decide (j.val+1 = R.start ∨ j.val+1 = R.finish)

theorem selects {z : R.Slot} {a : Axis M} (h : R.index z = a.val) :
    R.select a = some (z.1,R.sample z) := by
  rw [select,← h,located R.index_inj]; rfl

theorem reads {z : R.Slot} {a : Fin (2*M)} (h : R.index z = a.val) :
    R.read a = R.contact z := by
  rw [read,← h,located R.index_inj]; rfl

theorem slots_unique : uniqueAt R.select := by
  rintro a b ⟨i,j⟩ ha hb
  unfold select at ha hb
  obtain ⟨⟨l,k⟩,hl,he⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨⟨t,u⟩,ht,hu⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he hu
  have he' := he.1
  have hu' := hu.1
  subst l t
  have hh := congrArg Fin.val (he.2.trans hu.2.symm)
  simp only [sample] at hh
  have hs := R.span
  have heq : k = u := by
    apply Fin.ext
    split at hh <;> omega
  subst k
  exact Fin.ext ((locate_spec hl).trans (locate_spec ht).symm)

theorem gates_unique : uniqueAt R.read := by
  rintro a b ⟨i,j⟩ ha hb
  unfold read at ha hb
  obtain ⟨⟨l,k⟩,hl,he⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨⟨t,u⟩,ht,hu⟩ := Option.bind_eq_some_iff.mp hb
  simp only [contact] at he hu
  split at he <;> [skip; contradiction]
  split at hu <;> [skip; contradiction]
  simp only [Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at he hu
  have he' := Fin.ext he.1
  have hu' := Fin.ext hu.1
  subst l t
  have hs := R.span
  have heq : k = u := by
    apply Fin.ext
    by_cases h : i.val%2 = 0
    · simp only [if_pos h] at he hu; omega
    simp only [if_neg h] at he hu; omega
  subst k
  exact Fin.ext ((locate_spec hl).trans (locate_spec ht).symm)

theorem clear (j : Fin (2*M)) (h : R.read j ≠ none) : R.markEdge j = false := by
  have hb : ∃ z, locate R.index j.val = some z ∧ R.contact z ≠ none := by
    unfold read at h
    cases he : locate R.index j.val with
    | none => simp [he] at h
    | some z => exact ⟨z,rfl,by simpa [he] using h⟩
  obtain ⟨z,hz,hi⟩ := hb
  have he := locate_spec hz
  have ht := Nat.mul_le_mul_right R.n z.1.isLt
  rw [Nat.succ_mul] at ht
  unfold contact at hi
  split at hi <;> [skip;contradiction]
  simp only [markEdge,decide_eq_false_iff_not,finish]
  unfold index at he
  omega

def plan : Plan R.Count m M :=
  ⟨R.fits,R.select,R.read,R.markEdge,R.slots_unique,R.gates_unique,R.clear⟩

end Rail
end
end RenewalQEC.Distance.Surface.Square
