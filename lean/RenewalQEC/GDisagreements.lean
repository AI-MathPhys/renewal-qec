import RenewalQEC.GClosedRows

/-! # G.5. Noncontact checks impose even degree on exterior disagreements -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def terminal (z : Ext m) := lastBits (core z (empty m))

def differences (z y : Ext m) : Support m :=
  univ.filter fun u => u.2 ≠ center m ∧ terminal z u ≠ terminal y u

theorem differences_off (z y : Ext m) : off (differences z y) :=
  fun _ hu => (mem_filter.mp hu).2.1

theorem same_check {z y : Ext m} (h : fixed z = fixed y) (g : Gate m) (hg : inner g) :
    checkSign (terminal z) g = checkSign (terminal y) g := by
  have hi : bucket g.1 (center m) ≠ g.2 := fun he => hg (Prod.ext rfl he.symm)
  have he := congrFun h g
  simp only [fixed,rest,if_neg hi] at he
  unfold terminal
  rw [← observed_exact,← observed_exact,show (outcome (core z (empty m))).1 g none =
    (outcome (core y (empty m))).1 g none from he]

theorem inner_factor (z y : Ext m) (g : Gate m) (hg : inner g) (u : Pos m) :
    (if u.2 ≠ center m ∧ terminal z u ≠ terminal y u then factor g u else 1) =
      if touches g u then paritySign (terminal z u)*paritySign (terminal y u) else 1 := by
  by_cases hu : touches g u
  · have hn : u.2 ≠ center m := by
      intro e
      have ht := hu.2
      rw [e] at ht
      exact hg (Prod.ext rfl ht.symm)
    simp only [factor,mem_ports,hu,hg,and_self,ite_true]
    cases terminal z u <;> cases terminal y u <;> norm_num [paritySign,hn]
  simp [factor,mem_ports,hu]

theorem port_product (x : Pos m → Bool) (g : Gate m) :
    (∏ u, if touches g u then paritySign (x u) else 1) = checkSign x g := by
  rw [Fintype.prod_prod_type,prod_comm,checkSign,piece,piece,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hn : g.1.castSucc ≠ g.1.succ := by simp [Fin.ext_iff]
  have he (i : Axis m) : (if touches g (i,j) then paritySign (x (i,j)) else 1) =
      (if i = g.1.castSucc then (if bucket g.1 j = g.2 then paritySign (x (i,j)) else 1) else 1) *
      (if i = g.1.succ then (if bucket g.1 j = g.2 then paritySign (x (i,j)) else 1) else 1) := by
    by_cases h1 : i = g.1.castSucc
    · subst i; simp [touches,hn]
    by_cases h2 : i = g.1.succ <;> simp [touches,h1,h2,Ne.symm hn]
  simp only [he,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

theorem differences_balance {z y : Ext m} (h : fixed z = fixed y) :
    balance (differences z y) none := by
  intro g
  by_cases hg : inner g
  · have he (u : Pos m) : (if touches g u then paritySign (terminal z u)*paritySign (terminal y u)
        else 1) = (if touches g u then paritySign (terminal z u) else 1) *
          (if touches g u then paritySign (terminal y u) else 1) := by split <;> simp
    rw [differences,prod_filter]
    simp only [inner_factor z y g hg,he,prod_mul_distrib,port_product,same_check h g hg]
    rw [← sq,check_unit]
    simp [target]
  simp [factor,mem_ports,hg,target]

end
end RenewalQEC.Distance.Surface.Square.Column
