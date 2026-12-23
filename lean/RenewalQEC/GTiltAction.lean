import RenewalQEC.GTiltScale

/-! # G.4–G.5. Compare tilted rows using one integer action for both bounds -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

variable {P T : Data} {V W Q R m S : ℕ} {v w q r t : ℝ} {F G : ℕ → ℕ → ℕ}

def adj (P : Data) (F : ℕ → ℕ → ℕ) : Data :=
  { P with wt := fun i s j => Nat.mul (P.wt i s j) (F i s) }

def entry (P : Data) (F : ℕ → ℕ → ℕ) (S i s j : ℕ) : ℝ :=
  (adj P F).wt i s j / ((P.D:ℝ)*S)

theorem wt (h : Ready P R) (hp : Live P = true) (hm : m ≤ 256) (hs : 10 < S)
    (he : steps P m S F = true) (i : Fin P.size) (s : Symbol) (j : Fin 4) :
    entry P F S i (code s) j ≤ weighted (normTable h hp) ((m:ℝ)/256) i s j ∧
    weighted (normTable h hp) ((m:ℝ)/256) i s j ≤ entry P F (S-10) i (code s) j := by
  obtain ⟨a,b⟩ := scalar h hp hm hs he i s
  have hn := (Cert.table h).mass i s j
  have hx (a : ℕ) : entry P F a i (code s) j =
      (Cert.table h).prob i s j * ((F i (code s):ℝ)/a) := by
    simp only [entry,adj,Nat.mul_eq,Nat.cast_mul,Cert.table,div_mul_div_comm]
  rw [hx,hx]
  have hy : weighted (normTable h hp) ((m:ℝ)/256) i s j =
      (Cert.table h).prob i s j * ((mass P i s ^ 2)^((m:ℝ)/256) / mass P i s) := by
    simp only [weighted,normTable,div_mul_eq_mul_div,mul_div_assoc]
  rw [hy]
  exact ⟨mul_le_mul_of_nonneg_left a hn,mul_le_mul_of_nonneg_left b hn⟩

def scaled (P T : Data) (F G : ℕ → ℕ → ℕ) (z : ℕ → ℕ → ℕ) (S i k : ℕ) : ℝ :=
  act (adj P F) (adj T G) z i k / ((P.D:ℝ)*S*(T.D*S))

theorem scaled_eq (P T : Data) (F G : ℕ → ℕ → ℕ) (z : ℕ → ℕ → ℕ) (S i k : ℕ) :
    scaled P T F G z S i k =
      ∑ s : Symbol, ∑ j : Fin 4, ∑ l : Fin 4,
        entry P F S i (code s) j * entry T G S k (code (reverse s)) l *
          z (P.dst i (code s) j) (T.dst k (code (reverse s)) l) := by
  simp only [scaled,act_eq,Nat.cast_sum,Nat.cast_mul,sum_div,entry,div_mul_div_comm,adj]
  simp only [div_mul_eq_mul_div]

theorem rest (hm : m ≤ 256) : 1 - (m:ℝ)/256 = (↑(256-m:ℕ):ℝ)/256 := by
  rw [Nat.cast_sub hm]
  push_cast
  ring


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
