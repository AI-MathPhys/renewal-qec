import RenewalQEC.GCertPair

/-! # G.4–G.5. Row inequalities on the two opposite-bit rectangles -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

def rowOK (P T : Data) (z : ℕ → ℕ → ℕ) (C A B : ℕ) (u : Bool) (i k : ℕ) :=
  let a := Nat.mul (Nat.mul (Nat.mul A P.D) T.D) (z i k)
  let b := Nat.mul B (act P T z i k)
  cond u (Nat.ble 4 (z i k) && Nat.ble b a)
    (Nat.ble 1 (z i k) && Nat.ble (z i k) C && Nat.ble a b)

def rect (P T : Data) (f : ℕ → ℕ → Bool) (i : ℕ) :=
  cond (P.bit i) (allBelow T.even (f i)) (allBelow T.odd (fun k => f i (Nat.add T.even k)))

def verify (P T : Data) (z : ℕ → ℕ → ℕ) (C A B : ℕ) (u : Bool) :=
  allBelow P.size (rect P T (rowOK P T z C A B u))

variable {P T : Data} {V W Q R : ℕ} {u : Bool} (h : Ready P R)
variable {i : Fin P.size} {s : Symbol} {j : Fin 3}
variable {C A B : ℕ} {z : ℕ → ℕ → ℕ} (g : Ready T R)

def opp (P T : Data) := pairs (fun i : Fin P.size => P.bit i) (fun k : Fin T.size => T.bit k)

theorem at_pair (hv : verify P T z C A B u = true)
    {p : Fin P.size × Fin T.size} (hp : p ∈ opp P T) :
    rowOK P T z C A B u p.1 p.2 = true := by
  change T.bit p.2 = !(P.bit p.1) at hp
  unfold verify at hv
  have hn := checked hv p.1.isLt
  unfold rect at hn
  cases hx : P.bit p.1 <;> rw [hx] at hn hp
  · simp only [cond_false] at hn
    have ht : T.even ≤ p.2.val := Nat.ble_eq.mp hp
    have hh := p.2.isLt
    unfold Data.size at hh
    have h1 := checked hn (show p.2.val - T.even < T.odd by omega)
    rwa [Nat.add_eq,Nat.add_sub_of_le ht] at h1
  simp only [cond_true] at hn
  have ht : ¬ T.even ≤ p.2.val := by
    intro he
    have hb : T.bit p.2 = true := Nat.ble_eq.mpr he
    rw [hb] at hp
    contradiction
  exact checked hn (lt_of_not_ge ht)

theorem subrow (hv : verify P T z C A B false = true)
    {p : Fin P.size × Fin T.size} (hp : p ∈ opp P T) :
    (1 ≤ z p.1 p.2 ∧ z p.1 p.2 ≤ C) ∧
      A*P.D*T.D*z p.1 p.2 ≤ B*act P T z p.1 p.2 := by
  have he := at_pair hv hp
  simpa only [rowOK,cond_false,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq] using he

theorem superrow (hv : verify P T z C A B true = true)
    {p : Fin P.size × Fin T.size} (hp : p ∈ opp P T) :
    4 ≤ z p.1 p.2 ∧ B*act P T z p.1 p.2 ≤ A*P.D*T.D*z p.1 p.2 := by
  have he := at_pair hv hp
  simpa only [rowOK,cond_true,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq] using he


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
