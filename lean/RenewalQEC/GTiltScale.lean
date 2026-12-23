import RenewalQEC.GTiltGrowth

/-! # G.4–G.5. Certify tilted coefficients by integer powers -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

def stepOK (P : Data) (m S i s a : ℕ) :=
  let x := total P i s
  Nat.ble S (Nat.mul 10 a) &&
    Check.tiltOK (x^2) (P.D^2) (P.D^2) m (S*P.D) (a*x) ((a+1)*x)

def steps (P : Data) (m S : ℕ) (F : ℕ → ℕ → ℕ) :=
  allBelow P.size fun i => allBelow 8 fun s => stepOK P m S i s (F i s)

variable {P T : Data} {V W Q R m S : ℕ} {v w q r t : ℝ} {F G : ℕ → ℕ → ℕ}

theorem bracket {a x D : ℕ} (hd : 0 < D) (hx : 0 < x)
    (hm : m ≤ 256) (hs : 10 < S) (ha : S ≤ 10*a)
    (hb : Check.tiltOK (x^2) (D^2) (D^2) m (S*D) (a*x) ((a+1)*x) = true) :
    (a:ℝ)/S ≤ (((x:ℝ)/D)^2)^((m:ℝ)/256) / (x/D) ∧
    (((x:ℝ)/D)^2)^((m:ℝ)/256) / (x/D) ≤ (a:ℝ)/(↑(S-10:ℕ):ℝ) := by
  have he := Check.power_bounds (by positivity) (by positivity) (by positivity) hm hb
  simp only [Check.Bounds,Surface.weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    div_self (show (D:ℝ)^2 ≠ 0 by positivity),one_rpow,mul_one] at he
  have he' : (a:ℝ)/S ≤ (((x:ℝ)/D)^2)^((m:ℝ)/256) / (x/D) ∧
      (((x:ℝ)/D)^2)^((m:ℝ)/256) / (x/D) ≤ ((a:ℝ)+1)/S := by
    have hp : 0 < S := by omega
    constructor <;> field_simp <;> linarith only [he.1,he.2]
  refine ⟨he'.1,he'.2.trans ?_⟩
  have hh : 0 < S-10 := by omega
  have hp : 0 < S := by omega
  have hl : (S:ℝ) ≤ 10*a := by exact_mod_cast ha
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_sub hs.le]
  push_cast
  linarith

theorem scalar (h : Ready P R) (hp : Live P = true)
    (hm : m ≤ 256) (hs : 10 < S) (he : steps P m S F = true)
    (i : Fin P.size) (s : Symbol) :
    (F i (code s):ℝ)/S ≤ (mass P i s ^ 2)^((m:ℝ)/256) / mass P i s ∧
    (mass P i s ^ 2)^((m:ℝ)/256) / mass P i s ≤ (F i (code s):ℝ)/(↑(S-10:ℕ):ℝ) := by
  unfold steps at he
  have h1 := checked he i.isLt
  have h2 := checked h1 (code_lt s)
  simp only [stepOK,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq] at h2
  exact bracket h.hd (pos hp i s) hm hs h2.1 h2.2


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
