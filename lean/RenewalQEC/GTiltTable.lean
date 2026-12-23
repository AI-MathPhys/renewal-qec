import RenewalQEC.GTiltMesh

/-! # G.4–G.5. Normalize the rounded weights at a common positive row sum -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

def total (P : Data) (i s : ℕ) := sum4 (P.wt i s)

def Live (P : Data) := allBelow P.size fun i => allBelow 8 fun s => Nat.ble 1 (total P i s)

variable {P T : Data} {V W Q R m : ℕ} {v w q r t : ℝ} {F G : ℕ → ℕ → ℕ}
variable {h : Ready P R} {g : Ready T R}

theorem pos (hp : Live P = true) (i : Fin P.size) (s : Symbol) :
    0 < total P i (code s) := by
  unfold Live at hp
  have h1 := checked hp i.isLt
  have h2 := checked h1 (code_lt s)
  exact Nat.ble_eq.mp h2

def mass (P : Data) (i : Fin P.size) (s : Symbol) : ℝ :=
  total P i (code s) / (P.D:ℝ)

theorem mass_pos (h : Ready P R) (hp : Live P = true) (i : Fin P.size) (s : Symbol) :
    0 < mass P i s := div_pos (by exact_mod_cast pos hp i s) (by exact_mod_cast h.hd)

def normTable (h : Ready P R) (hp : Live P = true) : Table (Fin P.size) (Fin 4) where
  x := (Cert.table h).x
  next := (Cert.table h).next
  scale i s := mass P i s ^ 2
  prob i s j := (Cert.table h).prob i s j / mass P i s
  nn := (Cert.table h).nn
  pos i s := pow_pos (mass_pos h hp i s) _
  mass i s j := div_nonneg ((Cert.table h).mass i s j) (mass_pos h hp i s).le

theorem norm_one (h : Ready P R) (hp : Live P = true) (i : Fin P.size) (s : Symbol) :
    ∑ j, (normTable h hp).prob i s j = 1 := by
  simp only [normTable,← sum_div,prob_sum]
  exact div_self (mass_pos h hp i s).ne'

theorem norm_dom (h : Ready P R) (hp : Live P = true) (hm : Minor (Cert.table h) v q r)
    (i : Fin P.size) (s : Symbol) (u : Mask 2) :
    (normTable h hp).scale i s *
      ∑ j, (normTable h hp).prob i s j * (normTable h hp).x ((normTable h hp).next i s j) u ≤
      forward v q r s ((normTable h hp).x i) u := by
  refine le_trans (le_of_eq ?_) (hm i s u)
  simp only [normTable,div_mul_eq_mul_div,← sum_div,avg]
  rw [prob_sum]
  have hh := mass_pos h hp i s
  change mass P i s ^ 2 * (_ / mass P i s) = mass P i s * _
  field_simp

theorem cover (h : Ready P R) (hp : Live P = true) (hv : Valid v q (1/R)) :
    Covers (normTable h hp) (fun i => P.bit i) v (1/R) :=
  ⟨(Cert.covers h hv).dom,(Cert.covers h hv).mass,fun i s j _ => (Cert.link h i s j).2,
    (Cert.covers h hv).start⟩


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
