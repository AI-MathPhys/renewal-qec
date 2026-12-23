import RenewalQEC.GCheckStart

/-! # G.4–G.5. Integer tests for both kinds of interpolation -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}
open Lattice
open scoped Classical
variable {V W R Q n : ℕ} {v w q r : ℝ} {b : Bool}

open Arithmetic

def ordinate (pow : Bool) (k : ℕ) := Nat.pow k (if pow then 2 else 4)

def bracket (pow : Bool) (b k S i : ℕ) :=
  let x := ordinate pow k
  let y := ordinate pow (Nat.succ k)
  let c := Nat.add (Nat.mul S x) (Nat.mul i (Nat.sub y x))
  Nat.mul b (if pow then Nat.mul c c else c)

def center (pow : Bool) (n a S : ℕ) :=
  Nat.mul (Nat.mul a (Nat.pow n 4)) (if pow then Nat.mul S S else S)

def fracOK (pow : Bool) (n a b k S l u : ℕ) :=
  Nat.ble (bracket pow b k S l) (center pow n a S) &&
  Nat.ble (center pow n a S) (bracket pow b k S u)

theorem ordinary_frac {k : ℕ} (hb : 0 < B)
    (h : fracOK false n A B k S l u = true) :
    Bounds S l u (((A:ℝ)*n^4/B-(k:ℝ)^4)/(((k:ℝ)+1)^4-(k:ℝ)^4)) := by
  have hk : k^4 < (k+1)^4 := Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide)
  have hd : 0 < ((k:ℝ)+1)^4-(k:ℝ)^4 := by rw [sub_pos];exact_mod_cast hk
  have hp : (0:ℝ) < B := by positivity
  simp only [fracOK,Bool.and_eq_true,Nat.ble_eq,bracket,center,ordinate,Bool.false_eq_true,
    if_false] at h
  have hl := Nat.cast_le (α := ℝ) |>.mpr h.1
  have hu := Nat.cast_le (α := ℝ) |>.mpr h.2
  change (↑(B*(S*k^4+l*((k+1)^4-k^4)) : ℕ):ℝ) ≤ ↑(A*n^4*S) at hl
  change (↑(A*n^4*S : ℕ):ℝ) ≤ ↑(B*(S*k^4+u*((k+1)^4-k^4)) : ℕ) at hu
  push_cast [Nat.cast_sub hk.le] at hl hu
  unfold Bounds
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> field_simp <;> linarith only [hl,hu]

theorem root_frac {k : ℕ} (hb : 0 < B)
    (h : fracOK true n A B k S l u = true) :
    Bounds S l u ((√((A:ℝ)*n^4/B)-(k:ℝ)^2)/(((k:ℝ)+1)^2-(k:ℝ)^2)) := by
  have hk : k^2 < (k+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide)
  have hd : 0 < ((k:ℝ)+1)^2-(k:ℝ)^2 := by rw [sub_pos];exact_mod_cast hk
  have hp : (0:ℝ) < B := by positivity
  simp only [fracOK,Bool.and_eq_true,Nat.ble_eq,bracket,center,ordinate,if_true] at h
  have hl : B*(S*k^2+l*((k+1)^2-k^2))^2 ≤ A*n^4*S^2 := by
    rw [sq (S*k^2+l*((k+1)^2-k^2)),sq S];exact h.1
  have hu : A*n^4*S^2 ≤ B*(S*k^2+u*((k+1)^2-k^2))^2 := by
    rw [sq (S*k^2+u*((k+1)^2-k^2)),sq S];exact h.2
  have h1 := Nat.cast_le (α := ℝ) |>.mpr hl
  have h2 := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast [Nat.cast_sub hk.le] at h1 h2
  have he : (√((A:ℝ)*n^4/B)*S)^2 = (A:ℝ)*n^4*S^2/B := by
    rw [mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div]
  unfold Bounds
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,div_le_iff₀ hd,sub_mul,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [he,le_div_iff₀ hp];linarith only [h1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,div_le_iff₀ hp];linarith only [h2]

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
