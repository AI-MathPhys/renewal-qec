import RenewalQEC.GConnected

/-! # G.5. Switching preserves the conditioned observations -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m : ℕ}

def pick (s : Pair m) (b : Bool) := if b then s.1 else s.2

theorem same_seed (s : Pair m) (b : Bool) {u : Pos m}
    (hu : u.1 = 0 ∨ u.2 = center m) :
    (pick (mix s) b).1 u = (pick s b).1 u := by
  by_cases h : Linked s u
  · cases b <;> simp [pick,mix,h]
  have he : s.1.1 u = s.2.1 u := by
    by_contra hn
    exact h (.seed hu hn)
  cases b <;> simp [pick,mix,h,he]

open scoped Classical in
def owner (s : Pair m) (g : Gate m) (b : Bool) := if live s g then b else !b

theorem same_input (s : Pair m) (g : Gate m) (b : Bool) {u : Pos m}
    (hu : touches g u) :
    (pick (mix s) b).1 u = (pick s (owner s g b)).1 u := by
  by_cases h : live s g
  · by_cases hl : Linked s u
    · cases b <;> simp [pick,mix,h,owner,hl]
    obtain ⟨v,hv,hd⟩ := h
    have he : s.1.1 u = s.2.1 u := by
      by_contra hn
      exact hl (.next hd hv hu hn)
    have hx : live s g := ⟨v,hv,hd⟩
    cases b <;> simp [pick,mix,hx,owner,hl,he]
  have hl : ¬Linked s u := fun hh => h ⟨u,hu,hh⟩
  cases b <;> simp [pick,mix,h,owner,hl]

theorem same_noise (s : Pair m) (g : Gate m) (b : Bool) (t : Fin 2) :
    (pick (mix s) b).2 (g,t) = (pick s (owner s g b)).2 (g,t) := by
  by_cases h : live s g <;> cases b <;> simp [pick,mix,owner,h]

theorem same_gate (s : Pair m) (g : Gate m) (b : Bool) (f : Site 2 → Bool) :
    checkSign (fun u => f ((pick (mix s) b).1 u)) g =
      checkSign (fun u => f ((pick s (owner s g b)).1 u)) g := by
  have e (i : Axis m) (hi : i = g.1.castSucc ∨ i = g.1.succ) :
      piece (fun u => f ((pick (mix s) b).1 u)) g i =
        piece (fun u => f ((pick s (owner s g b)).1 u)) g i := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : bucket g.1 j = g.2
    · rw [if_pos hj,if_pos hj]
      exact congrArg paritySign (congrArg f (same_input s g b (u := (i,j)) ⟨hi,hj⟩))
    · rw [if_neg hj,if_neg hj]
  exact congrArg₂ (· * ·) (e _ (.inl rfl)) (e _ (.inr rfl))

theorem same_observation (s : Pair m) (g : Gate m) (b : Bool) :
    observedBits (pick (mix s) b) g = observedBits (pick s (owner s g b)) g := by
  funext t
  cases t with
  | none => exact congrArg encode (same_gate s g b Prod.snd)
  | some t =>
    exact congrArg encode (congrArg₂ (· * ·) (same_gate s g b (fun z => z.1 t))
      (congrArg paritySign (same_noise s g b t)))

theorem mix_outcome {s : Pair m} {o : Out m}
    (ha : outcome s.1 = o) (hb : outcome s.2 = opposite o) :
    outcome (mix s).1 = o ∧ outcome (mix s).2 = opposite o := by
  have e (b : Bool) : outcome (pick (mix s) b) = outcome (pick s b) := by
    have hr (g : Gate m) (a : Bool) : observedBits (pick s a) g = o.1 g := by
      cases a
      · exact congrFun (congrArg Prod.fst hb) g
      · exact congrFun (congrArg Prod.fst ha) g
    refine Prod.ext (funext fun g => (same_observation s g b).trans
      ((hr g _).trans (hr g b).symm)) ?_
    exact congrArg encode (prod_congr rfl fun j _ => congrArg paritySign
      (congrArg Prod.snd (same_seed s b (u := (0,j)) (.inl rfl))))
  exact ⟨(e true).trans ha,(e false).trans hb⟩

end
end RenewalQEC.Distance.Surface.Square
