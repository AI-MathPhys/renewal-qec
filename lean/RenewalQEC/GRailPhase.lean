import RenewalQEC.GRail
import RenewalQEC.GPlanProof

/-! # G.5. Checkerboard arithmetic of the reflected copies -/
namespace RenewalQEC.Distance.Surface.Square.Rail
noncomputable section
open Real Finset
open scoped Classical
variable {m M : ℕ} {c : Choice m} (R : Rail c M)

theorem nonempty : R.start < R.finish := by
  have hp := R.pos
  have hk := R.many
  unfold finish
  exact Nat.lt_add_of_pos_right (by positivity)

theorem skip_row (a : Axis M) (h : a.val < R.start ∨ R.finish ≤ a.val) :
    R.plan.row a = none := by
  have hn : a.val ∉ Set.range R.index := by
    rintro ⟨z,hz⟩
    have := R.band z
    omega
  change R.select _ = _
  rw [select,missing hn]; rfl

theorem skip_gate (a : Fin (2*M)) (h : a.val < R.start ∨ R.finish ≤ a.val) :
    R.plan.gate a = none := by
  have hn : a.val ∉ Set.range R.index := by
    rintro ⟨z,hz⟩
    have := R.band z
    omega
  change R.read _ = _
  rw [read,missing hn]; rfl

theorem forward {l : ℕ} (h : l%2 = 0) : (l*R.n)%2 = 0 := by
  rw [Nat.mul_mod,h,zero_mul,Nat.zero_mod]

theorem backward {l : ℕ} (h : l%2 ≠ 0) : (l*R.n)%2 = R.n%2 := by
  rw [Nat.mul_mod,show l%2 = 1 by omega,one_mul,Nat.mod_mod]

theorem first_endpoint {A : Axis M} {J : ℕ} (ha : A.val = R.start) (hj : J+1 = R.start) :
    endpoint R.plan c A J c.2.1 := by
  let z : R.Slot := (⟨0,by have := R.many; omega⟩,⟨0,R.pos⟩)
  have hs : R.index z = A.val := by simp [index,z,ha]
  have hx : R.sample z = c.1.1 := by simp [sample,z]
  refine .inr (.inl ⟨z.1,?_,?_,rfl⟩)
  · rw [← hx]
    exact R.selects hs
  have he := R.phase
  unfold aligned at *
  unfold low
  split <;> omega

theorem middle {J : Fin (2*M)} {z : R.Slot} (he : R.index z = J.val)
    (h : z.2.val+1 < R.n) : internal R.plan c J := by
  let v : R.Slot := (z.1,⟨z.2.val+1,h⟩)
  have hv : R.index v = J.succ.val := by
    simp only [v,index,Fin.val_succ] at *
    omega
  have hl : R.plan.row J.castSucc = some (z.1,R.sample z) := R.selects he
  have hr : R.plan.row J.succ = some (z.1,R.sample v) := R.selects hv
  have hg : R.plan.gate J = R.contact z := R.reads he
  rw [contact,dif_pos h] at hg
  have hs := R.span
  have hbound : c.1.1.val+z.2.val < c.1.2.val := by omega
  have hp := R.phase
  unfold index at he
  unfold aligned at hp
  refine ⟨_,_,hg,?_⟩
  rw [hl,hr]
  by_cases hu : z.1.val%2 = 0
  · have := R.forward hu
    simp only [sample,v,if_pos hu,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,
      Fin.val_castSucc,Fin.val_succ,aligned,true_and]
    omega
  have := R.backward hu
  have hz := Nat.sub_add_cancel (show z.2.val + 1 ≤ c.1.2.val by omega)
  have hz' := Nat.sub_add_cancel (show z.2.val ≤ c.1.2.val by omega)
  refine ⟨?_,?_,?_,.inr ⟨?_,?_⟩⟩
  all_goals simp only [sample,v,if_neg hu,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,
    Fin.val_castSucc,Fin.val_succ,aligned,true_and,and_true] <;> omega

end
end RenewalQEC.Distance.Surface.Square.Rail
