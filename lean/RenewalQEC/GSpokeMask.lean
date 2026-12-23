import RenewalQEC.GCompanion

/-! # G.5. The physical contact mask uses exactly its two exterior sites -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def maskAt (z : Ext m) (i : Fin (2*m)) (t : Bool) := (z.1.1 (spoke (i,t))).1

theorem prior_center (z : Ext m) (i : Axis m) (a : Fin 2) :
    prior (core z (empty m)) a (i,center m) = false := by
  simp only [prior,core,base,mid_site,blank,flat]

theorem prior_mate (z : Ext m) (i : Fin (2*m)) (t : Bool) (a : Fin 2) :
    prior (core z (empty m)) a (if t then i.succ else i.castSucc,mate i) = maskAt z i t a := by
  unfold prior core base
  rw [other_site _ _ _ (_,mate i) (mate_off i)]
  rfl

theorem contact_half (z : Ext m) (i : Fin (2*m)) (t : Bool) (a : Fin 2) :
    piece (prior (core z (empty m)) a) (contact i) (if t then i.succ else i.castSucc) =
      paritySign (maskAt z i t a) := by
  let j := if t then i.succ else i.castSucc
  have he (k : Axis m) :
      (if bucket i k = bucket i (center m) then paritySign (prior (core z (empty m)) a (j,k))
        else 1) = if k = mate i then paritySign (maskAt z i t a) else 1 := by
    simp only [contact_pair]
    by_cases hk : k = mate i
    · subst k; simp only [j,or_true,ite_true,prior_mate]
    by_cases hc : k = center m
    · subst k; simp only [hk,or_false,ite_true,ite_false,prior_center]; rfl
    simp [hc,hk]
  change (∏ k, if bucket i k = bucket i (center m) then paritySign (prior (core z (empty m)) a (j,k)) else 1) = _
  simp only [he,prod_ite_eq',mem_univ,ite_true]

theorem delta_mask (z : Ext m) (i : Fin (2*m)) :
    (delta z).2 i = maskAt z i false + maskAt z i true := by
  funext a
  apply sign_inj
  change paritySign ((extract (view z (empty m))).2 i a) =
    paritySign (maskAt z i false a ^^ maskAt z i true a)
  have h0 := contact_half z i false a
  have h1 := contact_half z i true a
  simp only [Bool.false_eq_true,ite_false,ite_true] at h0 h1
  rw [contact_exact,checkSign,show (contact i).1 = i by rfl,h0,h1,paritySign_xor]
  exact mul_one _

end
end RenewalQEC.Distance.Surface.Square.Column
