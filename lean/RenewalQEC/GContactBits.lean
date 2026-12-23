import RenewalQEC.GContact

/-! # G.5. The readout and parity factors cancel the hidden intermediate masks -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def sample (x : Obs m) (h : Masks m) (b : Back m) :=
  assemble (siteVec x h) (readVec x h) b
def base (x : Obs m) (b : Back m) := sample x (blank m) b
def observe (x : Obs m) (b : Back m) := outcome (base x b)

theorem mid_site (x : Obs m) (h : Masks m) (b : Back m) (i : Axis m) :
    (sample x h b).1 (i,center m) = (h i,x.1 i) :=
  fill_in mid mid_inj _ b.1 i

theorem other_site (x : Obs m) (h : Masks m) (b : Back m) (u : Pos m)
    (hu : u.2 ≠ center m) : (sample x h b).1 u =
      b.1 ⟨u,fun ⟨_,e⟩ => hu (congrArg (fun y : Pos m => y.2) e.symm)⟩ :=
  fill_out mid mid_inj (siteVec x h) b.1
    ⟨u,fun ⟨_,e⟩ => hu (congrArg (fun y : Pos m => y.2) e.symm)⟩

theorem last_sample (x : Obs m) (h : Masks m) (b : Back m) :
    lastBits (sample x h b) = lastBits (base x b) := by
  funext u
  obtain ⟨i,j⟩ := u
  by_cases hj : j = center m
  · subst j; simp only [lastBits,base,mid_site]
  simp only [lastBits,base,other_site _ _ _ (i,j) hj]

def prior (s : Trial m) (a : Fin 2) := fun u => (s.1 u).1 a

theorem piece_sample (x : Obs m) (h : Masks m) (b : Back m) (g : Gate m) (i : Axis m) (a : Fin 2) :
    piece (prior (sample x h b) a) g i = piece (prior (base x b) a) g i *
      (if bucket g.1 (center m) = g.2 then paritySign (h i a) else 1) := by
  let c := if bucket g.1 (center m) = g.2 then paritySign (h i a) else (1:ℝ)
  have he : (∏ j : Axis m, if j = center m then c else 1) = c := by simp
  change _ = _ * c
  rw [← he,piece,piece,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = center m
  · subst j
    simp only [c,prior,base,mid_site,blank,flat,ite_true]
    split <;> simp [paritySign]
  simp only [prior,base,other_site _ _ _ (i,j) hj,if_neg hj,mul_one]

theorem ignore_hidden (x : Obs m) (h : Masks m) (b : Back m) :
    outcome (sample x h b) = observe x b := by
  have hh := last_sample x h b
  unfold lastBits at hh
  refine Prod.ext (funext fun g => funext fun a => ?_) ?_
  · cases a with
    | none => simp only [observe,outcome,observedBits,hh]
    | some a =>
      suffices checkSign (prior (sample x h b) a) g * paritySign ((sample x h b).2 (g,a)) =
          checkSign (prior (base x b) a) g * paritySign ((base x b).2 (g,a)) from
        congrArg encode this
      have he := contact_noise x h b.2 g a
      change (sample x h b).2 (g,a) = _ at he
      rw [checkSign,piece_sample,piece_sample,checkSign,he]
      split
      · rename_i hg
        have hn : (base x b).2 (g,a) = x.2 g.1 a := by
          have hn' := contact_noise x (blank m) b.2 g a
          rw [if_pos hg] at hn'
          simpa only [blank,flat,Bool.xor_false] using hn'
        rw [hn,paritySign_xor,paritySign_xor]
        ring_nf
        simp [Methods.Patch.unit]
      simp only [mul_one]; rfl
  simp only [observe,outcome,hh]

end
end RenewalQEC.Distance.Surface.Square.Column
