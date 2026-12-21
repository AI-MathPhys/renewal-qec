import RenewalQEC.DistanceCollision

/-! # A.7. The partition of the twelve readout-assisted collisions -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau

inductive Family where
  | first | second | third
  deriving DecidableEq

def family (t : Code) : Option Family :=
  match t with
  | (1,0,2) => some .third
  | (1,2,0) => some .third
  | (1,2,3) => some .third
  | (1,3,2) => some .third
  | (2,1,2) => some .first
  | (2,1,3) => some .second
  | (2,2,0) => some .second
  | (2,2,2) => some .first
  | (3,0,2) => some .second
  | (3,2,1) => some .first
  | (3,2,2) => some .first
  | (3,3,1) => some .second
  | _ => none

def size (f : Family) := grid fun t => if family t = some f then 1 else 0

theorem partition : (∀ t : Code, group t = .collision ↔ (family t).isSome) ∧
    (∀ f : Family, size f = 4) := by
  constructor
  · exact fun ⟨i,j,k⟩ => (show ∀ i j k : Fin 4, group (i,j,k) = .collision ↔
      (family (i,j,k)).isSome from by decide +kernel) i j k
  · intro f; cases f <;> decide +kernel

def slopeA : Family → ℕ
  | .third => 128
  | _ => 64

def slopeB : Family → ℕ
  | .first => 64
  | .second => 16
  | .third => 80

def checkClass (t : Code) (b : Bool) (k m n : ℕ) : Bool :=
  decide (valid 0 (obsOf t) b k ∧ (counts (obsOf t) b 0).1 = m ∧
    valid 3 (obsOf t) b k ∧ (counts (obsOf t) b 3).1 = n)

def collisionCheck (t : Code) : Bool :=
  match family t with
  | none => true
  | some f =>
    let b := decide (t.1 ≠ 3)
    checkClass t b 0 64 16 && checkClass t (!b) 1 (slopeA f) (slopeB f)

set_option maxHeartbeats 4000000 in
theorem collision1 : ∀ j k : Fin 4, collisionCheck (1,j,k) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem collision2 : ∀ j k : Fin 4, collisionCheck (2,j,k) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem collision3 : ∀ j k : Fin 4, collisionCheck (3,j,k) = true := by decide +kernel

theorem both_classes {t : Code} {f : Family} (hf : family t = some f) :
    ∃ b, checkClass t b 0 64 16 ∧ checkClass t (!b) 1 (slopeA f) (slopeB f) := by
  have hc : collisionCheck t = true := by
    rcases t with ⟨i,j,k⟩
    fin_cases i
    · exact (show ∀ j k : Fin 4, collisionCheck (0,j,k) = true from by decide +kernel) j k
    · exact collision1 j k
    · exact collision2 j k
    · exact collision3 j k
  simp only [collisionCheck,hf,Bool.and_eq_true] at hc
  exact ⟨_,hc⟩

end Plateau
end
end RenewalQEC.Distance
