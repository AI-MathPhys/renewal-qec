import RenewalQEC.GPaired

/-! # G.3. Full histories and exact randomized error probabilities -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

variable {m : ℕ}

def letter : Letters → Site 2
  | none => (stepMask 2 1,true)
  | some z => boundaryWord 2 z

theorem nonflat (b : Bool) : stepMask 2 1 ≠ flat 2 b := by
  intro h
  have ha := congrFun h (0 : Fin 2)
  have hb := congrFun h (1 : Fin 2)
  simp [flat,stepMask] at ha hb
  exact Bool.false_ne_true (ha.symm.trans hb)

theorem letter_inj : Function.Injective letter := by
  rintro (_|a) (_|b) h
  · rfl
  · exact False.elim (nonflat b.1 (congrArg Prod.fst h))
  · exact False.elim (nonflat a.1 (congrArg Prod.fst h.symm))
  · exact congrArg some (boundary_injective (by decide : 0 < 2) h)

theorem letter_mass (v : ℝ) (i : Letters) : law v (letter i) = Q v i := by
  have he : interior (stepMask 2 1) := ⟨0,rfl⟩
  rcases i with _|⟨_|_,_|_⟩ <;>
    simp [law,source,renewal,site,letter,boundaryWord,single,Q,five,four,
      nonflat,he,flat_ne (by decide : 0 < 2)]
  ring

theorem randomized_sum {K : ℕ} (P : Site K → ℝ) (δ : Rule K m) :
    risk (experiment P 0 (2*m)) δ =
      ∑ x : Pattern K m, iidMass P x * (1-δ.prob (clean x) (label x)) := by
  let n := 2*m
  let f (s : Fin n → Bool) (b : Bool) (x : Chain K n) (y : Fin n → Mask K) :=
    history P 0 (s,y) b x * (1-δ.prob (s,y) b)
  rw [risk,Fintype.sum_prod_type,← (unpack K (2*m)).sum_comp,Fintype.sum_prod_type,
    ← (terminalEquiv (2*m)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ y, ∑ b, ∑ x, f s b x y := by simp only [experiment,f,sum_mul]; rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_eq_single (diff x)]
      · have hu : (fun i => (unpack K n (terminalEquiv n (s,b),x) i).2) = terminalEquiv n (s,b) := rfl
        unfold iidMass clean label f
        rw [hu, Equiv.symm_apply_apply]
        change _ = prior P (terminalEquiv n (s,b)) x * (1-δ.prob (s,diff x) b)
        simp [history,clean_channel]
      · intro y hy; simp [f,history,noiseless,Ne.symm hy]

end
end RenewalQEC.Distance.OneRecord.Paired
