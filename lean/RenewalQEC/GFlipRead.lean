import RenewalQEC.GSupportSquare
import RenewalQEC.GCoupled

/-! # G.5. Toggling one physical readout bit and differentiating the square -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m : ℕ} {p v q r : ℝ}

def flipData (i : Early m) (o : Out m) : Out m :=
  (fun g t => if (g,t) = (i.1,some i.2) then !o.1 g t else o.1 g t,o.2)

theorem flipData_twice (i : Early m) : Function.Involutive (flipData i) := by
  intro o
  refine Prod.ext (funext fun g => funext fun t => ?_) rfl
  simp only [flipData]
  split <;> simp

def flipOut (i : Early m) := (flipData_twice i).toPerm

def flipNoise (i : Early m) (s : Trial m) : Trial m :=
  (s.1,fun j => if j = i then !s.2 j else s.2 j)

theorem flipNoise_twice (i : Early m) : Function.Involutive (flipNoise i) := by
  intro s
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [flipNoise]
  split <;> simp

theorem flip_observed (i : Early m) (s : Trial m) :
    outcome (flipNoise i s) = flipOut i (outcome s) := by
  obtain ⟨a,b⟩ := i
  let i : Early m := (a,b)
  refine Prod.ext (funext fun g => funext fun t => ?_) rfl
  change observedBits (flipNoise i s) g t = (flipData i (outcome s)).1 g t
  cases t with
  | none => simp [flipData,outcome,observedBits,flipNoise]
  | some t =>
    simp only [i,flipData,outcome,observedBits,flipNoise,Prod.mk.injEq,Option.some.injEq]
    split
    · generalize hz : checkSign (fun u => (s.1 u).1 t) g = z
      have hu := check_unit (fun u => (s.1 u).1 t) g
      rw [hz] at hu
      rcases sq_eq_one_iff.mp hu with he|he <;> cases s.2 (g,t) <;>
        norm_num [he,encode,paritySign]
    · rfl

theorem record_swap (p v q r : ℝ) (o : Out m) (i : Early m) :
    mass p v q r (flipOut i o) =
      ∑ s, if outcome s = o then raw p v q r (flipNoise i s) else 0 := by
  unfold mass
  rw [← Equiv.sum_comp (flipNoise_twice i).toPerm]
  refine sum_congr rfl fun s _ => ?_
  change (if outcome (flipNoise i s) = flipOut i o then _ else _) = _
  simp only [flip_observed,(flipOut i).injective.eq_iff]
  split <;> rfl

theorem raw_slope (p v r : ℝ) (hq : 0 < 1-2*q) (s : Trial m) :
    HasDerivAt (fun x => raw p v x r s)
      ((∑ i, (raw p v q r (flipNoise i s)-raw p v q r s))/(1-2*q)) q := by
  have hd := (HasDerivAt.fun_finsetProd (u := univ) (f := fun i => bitProb (s.2 i))
    (fun i _ => bit_slope _ hq)).const_mul (∏ u, localLaw p v r u (s.1 u))
  refine hd.congr_deriv ?_
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have he : (∏ j ∈ univ.erase i, bern q ((flipNoise i s).2 j)) =
      ∏ j ∈ univ.erase i, bern q (s.2 j) :=
    prod_congr rfl fun j hj => by simp only [flipNoise,if_neg (mem_erase.mp hj).1]
  unfold raw
  rw [← mul_prod_erase _ (fun j => bern q ((flipNoise i s).2 j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => bern q (s.2 j)) (mem_univ i),he,smul_eq_mul]
  simp only [bitProb,bern,flipNoise,ite_true]
  ring

theorem mass_slope (p v r : ℝ) (hq : 0 < 1-2*q) (o : Out m) :
    HasDerivAt (fun x => mass p v x r o) (slope flipOut (mass p v q r) q o) q := by
  have hd (s : Trial m) (_ : s ∈ univ) :
      HasDerivAt (fun x => if outcome s = o then raw p v x r s else 0)
        (if outcome s = o then (∑ i, (raw p v q r (flipNoise i s)-raw p v q r s))/(1-2*q)
          else 0) q := by
    by_cases hh : outcome s = o
    · simpa only [if_pos hh] using raw_slope p v r hq s
    · simp only [if_neg hh]; exact hasDerivAt_const _ _
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  simp only [slope,record_swap]
  simp only [mass,← sum_sub_distrib,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by by_cases he : outcome s = o <;> simp [he]

end
end RenewalQEC.Distance.Surface.Square
