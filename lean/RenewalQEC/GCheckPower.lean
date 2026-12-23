import RenewalQEC.GLatticeCrossings

/-! # G.4–G.5. Integer verification of a proposed bound for a dyadic tilt -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}

def Bounds (S l u : ℕ) (t : ℝ) := (l:ℝ) ≤ t*S ∧ t*S ≤ u

def tiltOK (A B D m S l u : ℕ) :=
  let c := Nat.pow (Nat.mul S A) m
  let d := Nat.pow (Nat.mul S B) (Nat.sub 256 m)
  let p := Nat.mul c d
  Nat.ble (Nat.pow (Nat.mul l D) 256) p && Nat.ble p (Nat.pow (Nat.mul u D) 256)

theorem power_bounds (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hm : m ≤ 256) (h : tiltOK A B D m S l u = true) :
    Bounds S l u (Surface.weight ((m:ℝ)/256) (A/D) (B/D)) := by
  have hd : (0:ℝ) < D := by positivity
  have ha : (0:ℝ) < A/D := by positivity
  have hb : (0:ℝ) < B/D := by positivity
  let t := Surface.weight ((m:ℝ)/256) (A/D) (B/D) * S
  have ht : 0 ≤ t := mul_nonneg (Graph.positive_weight ha hb _).le (Nat.cast_nonneg _)
  have he : (t*D)^256 = ((S:ℝ)*A)^m*(S*B:ℝ)^(256-m) := by
    rw [show t*D = Surface.weight ((m:ℝ)/256) (A/D) (B/D) * ((S:ℝ)*D) by unfold t;ring,
      mul_pow,Certificate.dyadic_pow ha hb hm]
    have hh : ((S:ℝ)*D)^256 = ((S:ℝ)*D)^m*((S:ℝ)*D)^(256-m) := by
      rw [← pow_add,Nat.add_sub_of_le hm]
    rw [hh,mul_mul_mul_comm,← mul_pow,← mul_pow]
    field_simp
  simp only [tiltOK,Bool.and_eq_true,Nat.ble_eq] at h
  have hl : ((l:ℝ)*D)^256 ≤ (t*D)^256 := by rw [he]; exact_mod_cast h.1
  have hu : (t*D)^256 ≤ ((u:ℝ)*D)^256 := by rw [he]; exact_mod_cast h.2
  constructor
  · by_contra! hh
    exact hl.not_gt (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hh hd)
      (mul_nonneg ht hd.le) (by decide))
  by_contra! hh
  exact hu.not_gt (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hh hd)
    (by positivity) (by decide))

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
