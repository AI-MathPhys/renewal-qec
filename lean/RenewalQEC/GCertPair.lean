import RenewalQEC.GCertSide

/-! # G.4–G.5. Sparse integer action and physical half-tilt action -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

def term (z : ℕ → ℕ → ℕ) (i j a b : ℕ) :=
  cond (Nat.beq b 0) 0 (Nat.mul b (z i j)) * a

def inner (T : Data) (z : ℕ → ℕ → ℕ) (k t x a : ℕ) :=
  cond (Nat.beq a 0) 0 (sum4 fun l => term z x (T.dst k t l) a (T.wt k t l))

def part (P T : Data) (z : ℕ → ℕ → ℕ) (i k s : ℕ) :=
  sum4 fun j => inner T z k (Nat.xor s 4) (P.dst i s j) (P.wt i s j)

def act (P T : Data) (z : ℕ → ℕ → ℕ) (i k : ℕ) :=
  sum8 (part P T z i k)

variable {P T : Data} {V W Q R : ℕ} {u : Bool} (h : Ready P R)
variable {i : Fin P.size} {s : Symbol} {j : Fin 3}
variable (g : Ready T R) (z : ℕ → ℕ → ℕ)

theorem term_eq (i j a b : ℕ) : term z i j a b = a*b*z i j := by
  by_cases hb : b = 0
  · simp [term,hb]
  have he : Nat.beq b 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hb)
  simp only [term,he,cond_false,Nat.mul_eq]
  ring

theorem inner_eq (T : Data) (k t x a : ℕ) :
    inner T z k t x a = ∑ l : Fin 4, a*T.wt k t l*z x (T.dst k t l) := by
  by_cases ha : a = 0
  · simp [inner,ha]
  have he : Nat.beq a 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp ha)
  simp only [inner,he,cond_false,sum_four,term_eq]

theorem act_eq (P T : Data) (i k : ℕ) :
    act P T z i k = ∑ s : Symbol, ∑ j : Fin 4, ∑ l : Fin 4,
      P.wt i (code s) j*T.wt k (code (reverse s)) l*
        z (P.dst i (code s) j) (T.dst k (code (reverse s)) l) := by
  rw [← symbols.sum_comp,act,sum_eight]
  refine sum_congr rfl fun s _ => ?_
  simp only [part,sum_four,inner_eq,symbols,Equiv.coe_fn_mk,code_sym,reverse_sym]

def vec (P T : Data) (z : ℕ → ℕ → ℕ) (C : ℕ) (i : Fin P.size × Fin T.size) : ℝ :=
  z i.1 i.2 / (C:ℝ)

theorem pair_eq (C : ℕ) (i : Fin P.size × Fin T.size) :
    applyPair (table h) (table g) (vec P T z C) i =
      (act P T z i.1 i.2:ℝ) / (P.D * (T.D:ℝ) * C) := by
  simp only [act_eq,applyPair,table,vec,Nat.cast_sum,Nat.cast_mul,sum_div,div_mul_div_comm]


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
