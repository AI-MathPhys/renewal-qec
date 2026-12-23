import RenewalQEC.GRecoverRows

/-! # G.5. The two coordinates of the reduced observation are translated by the exterior -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem rest_fixed (z : Ext m) (x : Obs m) : rest (view z x) = fixed z := by
  funext g
  unfold fixed rest
  split
  · rfl
  rename_i hg
  have he (i : Axis m) : piece (lastBits (core z x)) g i =
      piece (lastBits (core z (empty m))) g i := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = center m
    · subst j; simp only [if_neg hg]
    simp only [lastBits,core_else z x i j hj]
  change (outcome (core z x)).1 g none = (outcome (core z (empty m))).1 g none
  apply sign_inj
  rw [observed_exact,observed_exact,checkSign,checkSign,he,he]

theorem same_prior (z : Ext m) (x : Obs m) (a : Fin 2) :
    prior (core z x) a = prior (core z (empty m)) a := by
  funext u
  obtain ⟨i,j⟩ := u
  by_cases hj : j = center m
  · subst j; simp only [prior,core,base,mid_site]
  simp only [prior,core_else z x i j hj]

theorem contact_exact (z : Ext m) (x : Obs m) (i : Fin (2*m)) (a : Fin 2) :
    paritySign ((extract (view z x)).2 i a) =
      checkSign (prior (core z (empty m)) a) (contact i)*paritySign (x.2 i a) := by
  have hn : (core z x).2 (contact i,a) = x.2 i a := by
    have hh := contact_noise (shifted z.2 x) (blank m) z.1.2 (contact i) a
    rw [if_pos (show bucket (contact i).1 (center m) = (contact i).2 from rfl)] at hh
    simpa only [blank,flat,Bool.xor_false] using hh
  change paritySign (encode (checkSign (prior (core z x) a) (contact i) *
    paritySign ((core z x).2 (contact i,a)))) = _
  rw [same_prior,hn,decode (by rw [mul_pow,check_unit,Methods.Patch.unit,one_mul])]

theorem extract_shift (z : Ext m) (x : Obs m) : extract (view z x) = x + delta z := by
  refine Prod.ext (funext (shift_rows z x)) (funext fun i => funext fun a => ?_)
  apply sign_inj
  change _ = paritySign (x.2 i a ^^ (extract (view z (empty m))).2 i a)
  rw [contact_exact,paritySign_xor,contact_exact]
  simp only [show (empty m).2 i a = false from rfl,show paritySign false = 1 by rfl,one_mul,mul_comm]

def project (o : Out m) : Rem m × Obs m := (rest o,extract o)

theorem projected (z : Ext m) (x : Obs m) : project (view z x) = (fixed z,x + delta z) :=
  Prod.ext (rest_fixed z x) (extract_shift z x)

end
end RenewalQEC.Distance.Surface.Square.Column
