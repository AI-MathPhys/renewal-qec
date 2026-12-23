import RenewalQEC.GPhysicalP9

/-! # G.5. Distinct pairs of exterior sites adjoining the column contacts -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem mate_exists (i : Fin (2*m)) : ∃ j : Axis m, j ≠ center m ∧
    bucket i j = bucket i (center m) := by
  by_cases h : (m+i.val%2)%2 = 0
  · refine ⟨⟨m+1,by omega⟩,?_,?_⟩ <;> simp only [Ne,Fin.ext_iff,bucket,center] <;> omega
  refine ⟨⟨m-1,by omega⟩,?_,?_⟩ <;> simp only [Ne,Fin.ext_iff,bucket,center] <;> omega

def mate (i : Fin (2*m)) := (mate_exists i).choose

theorem mate_off (i : Fin (2*m)) : mate i ≠ center m := (mate_exists i).choose_spec.1
theorem mate_group (i : Fin (2*m)) : bucket i (mate i) = bucket i (center m) :=
  (mate_exists i).choose_spec.2

theorem contact_pair (i : Fin (2*m)) (j : Axis m) :
    bucket i j = bucket i (center m) ↔ j = center m ∨ j = mate i := by
  refine ⟨fun he => ?_,by rintro (rfl|rfl); exact rfl; exact mate_group i⟩
  have hg := mate_group i
  have hn := mate_off i
  simp only [Ne,Fin.ext_iff,bucket,center] at *
  omega

theorem contact_unique (u : Outer m) (i j : Fin (2*m))
    (hi : touches (contact i) u.val) (hj : touches (contact j) u.val) : i = j := by
  have ho := off_mid u
  simp only [touches,contact,Ne,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,bucket,center]
    at hi hj ho ⊢
  omega

def spoke (z : Fin (2*m) × Bool) : Outer m :=
  ⟨(if z.2 then z.1.succ else z.1.castSucc,mate z.1),
    fun ⟨_,h⟩ => mate_off z.1 (congrArg (fun p : Pos m => p.2) h.symm)⟩

theorem spoke_touches (i : Fin (2*m)) (b : Bool) :
    touches (contact i) (spoke (i,b)).val := by
  refine ⟨?_,mate_group i⟩
  cases b <;> simp [spoke,contact]

theorem spoke_inj : Function.Injective (@spoke m) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hij := contact_unique (spoke (i,a)) i j (spoke_touches i a)
    (by rw [he]; exact spoke_touches j b)
  subst j
  have hr := congrArg (fun x : Outer m => x.val.1.val) he
  cases a <;> cases b <;> simp [spoke] at hr ⊢

end
end RenewalQEC.Distance.Surface.Square.Column
