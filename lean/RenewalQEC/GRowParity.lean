import RenewalQEC.GSquareTail

/-! # G.5. The terminal shift has odd parity across every row -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m : ℕ}

def lastBits (s : Trial m) : Pos m → Bool := fun u => (s.1 u).2
def rowSign (s : Trial m) (i : Axis m) :=
  ∏ j : Axis m, paritySign (lastBits s (i,j))
def oddSign (s : Pair m) (i : Axis m) := rowSign s.1 i * rowSign s.2 i

theorem piece_unit (x : Pos m → Bool) (g : Gate m) (i : Axis m) :
    piece x g i ^ 2 = 1 := by
  unfold piece
  rw [← prod_pow]
  refine prod_eq_one fun _ _ => ?_
  split
  · exact Methods.Patch.unit _
  · simp

theorem check_unit (x : Pos m → Bool) (g : Gate m) : checkSign x g ^ 2 = 1 := by
  rw [checkSign,mul_pow,piece_unit,piece_unit,one_mul]

theorem pieces (s : Trial m) (i : Fin (2*m)) (a : Axis m) :
    (∏ k : Fin (m+1), piece (lastBits s) (i,k) a) = rowSign s a := by
  unfold piece
  rw [prod_comm]
  simp [rowSign]

theorem row_unit (s : Trial m) (a : Axis m) : rowSign s a ^ 2 = 1 :=
  Methods.Patch.norm (fun j => lastBits s (a,j))

theorem observed_exact (s : Trial m) (g : Gate m) :
    paritySign ((outcome s).1 g none) = checkSign (lastBits s) g :=
  decode (check_unit _ _)

theorem label_exact (s : Trial m) : paritySign (outcome s).2 = rowSign s 0 :=
  decode (row_unit s 0)

theorem odd_rows {s : Pair m} {o : Out m} (hl : outcome s.1 = o)
    (hr : outcome s.2 = opposite o) (a : Axis m) : oddSign s a = -1 := by
  induction a using Fin.induction with
  | zero =>
    rw [oddSign,← label_exact,← label_exact,hl,hr]
    cases hh : o.2 <;> norm_num [opposite,hh,paritySign]
  | succ i ih =>
    have he (g : Gate m) : checkSign (lastBits s.1) g = checkSign (lastBits s.2) g := by
      rw [← observed_exact,← observed_exact,hl,hr]; rfl
    have h' : oddSign s i.castSucc * oddSign s i.succ = 1 := by
      unfold oddSign
      rw [mul_mul_mul_comm,← pieces s.1 i,← pieces s.1 i i.succ,
        ← pieces s.2 i,← pieces s.2 i i.succ,← prod_mul_distrib,← prod_mul_distrib]
      change (∏ k, checkSign (lastBits s.1) (i,k)) * (∏ k, checkSign (lastBits s.2) (i,k)) = 1
      simp_rw [he]
      rw [← sq,← prod_pow]
      exact prod_eq_one fun _ _ => check_unit _ _
    rw [ih] at h'
    linarith

theorem coupled_odd {p v w q r : ℝ} {o : Out m} {s : Pair m}
    (hs : kernel p v w q r o s ≠ 0) (i : Fin (2*m)) (a : Axis m) :
    (∏ k : Fin (m+1), piece (lastBits (coupled s).1) (i,k) a *
      piece (lastBits (coupled s).2) (i,k) a) = -1 := by
  obtain ⟨hl,hr⟩ := kernel_supported hs
  rw [prod_mul_distrib,pieces,pieces]
  exact odd_rows hl hr a

end
end RenewalQEC.Distance.Surface.Square
