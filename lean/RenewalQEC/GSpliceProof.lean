import RenewalQEC.GSpliceEmit

/-! # G.5. The logical orientation and every check of a joined layout -/
namespace RenewalQEC.Distance.Surface.Square.Splice
noncomputable section
open Real Finset Match
open scoped Classical
variable {I J : Type} {m n W M : ℕ} (P : Splice I J m n W M)
  (f : Axis m → Bool) (g : Axis n → Bool) (z : Axis W → Bool)
  (a : Vector3 m) (b : Vector3 n)

variable {u : Vector3 m} {v : Vector3 n} {x y : Inputs I J m n} {s : Trial M}

theorem same_cap {U : ℕ} {h : U ≤ M} {l : Axis U → Bool} {i : ℕ}
    {X Y X' Y' : Trial M} {A : Axis M}
    (hx : copies P.fit X Y A (filler fun _ => false) (filler z) 0)
    (hy : copies h X' Y' A (filler fun _ => false) (filler l) 0)
    (he : stripeSign (widen P.fit z) i = stripeSign (widen h l) i) :
    flux X Y A i = flux X' Y' A i := by
  funext k t
  rw [cap_flux hx,cap_flux hy,he]

theorem paired (hp : 0 < P.A.val)
    (h1 : stripeSign (widen P.fit z) (P.A.val-1) = stripeSign (widen P.D.fits f) (P.A.val-1))
    (h2 : stripeSign (widen P.fit z) P.A.val = stripeSign (widen P.E.fits g) P.A.val)
    (hD : outcome (P.D.draw f u s (fun i => y (.inl i))) =
      opposite (outcome (P.D.draw (fun _ => false) a s (fun i => x (.inl i)))))
    (hE : outcome (P.E.draw g v s (fun i => y (.inr i))) =
      opposite (outcome (P.E.draw (fun _ => false) b s (fun i => x (.inr i))))) :
    outcome (P.draw f g z u v s y) =
      opposite (outcome (P.draw (fun _ => false) (fun _ => false) (fun _ => false) a b s x)) := by
  let o : Axis m → Bool := fun _ => false
  let e : Axis n → Bool := fun _ => false
  let d : Axis W → Bool := fun _ => false
  have ha : (0 : Axis M) < P.A := hp
  have h0 := P.connector_row f g z a b s x y u v
  refine Prod.ext ?_ ((row_label (P.above f g z u v s y ha)).trans
    ((congrArg Prod.snd hD).trans (congrArg Bool.not (row_label (P.above o e d a b s x ha)).symm)))
  funext gate t
  obtain ⟨i,k⟩ := gate
  by_cases hi : i.val < P.A.val
  · refine switch_gate hD i (same_flux (P.above o e d a b s x hi)
      (P.above f g z u v s y hi) _) ?_ (P.above_read o e d a b s x hi)
        (P.above_read f g z u v s y hi) k t
    rcases (show i.succ ≤ P.A from hi).eq_or_lt with he|he
    · rw [he]
      have hj : P.A.val-1 = i.val := by rw [← he]; simp
      rw [hj] at h1
      exact P.same_cap z h0 (P.D.capped o f a u s _ _ P.upper) h1
    exact same_flux (P.above o e d a b s x he) (P.above f g z u v s y he) _
  have hj : P.A.val ≤ i.val := le_of_not_gt hi
  have hk : P.A < i.succ := Nat.lt_succ_of_le hj
  refine switch_gate hE i ?_ (same_flux (P.below o e d a b s x hk)
    (P.below f g z u v s y hk) _) (P.below_read o e d a b s x hj)
      (P.below_read f g z u v s y hj) k t
  rcases (show P.A ≤ i.castSucc from hj).eq_or_lt with he|he
  · rw [← he]
    have ht : P.A.val = i.val := congrArg Fin.val he
    rw [ht] at h2
    exact P.same_cap z h0 (P.E.capped e g b v s _ _ P.lower) h2
  exact same_flux (P.below o e d a b s x he) (P.below f g z u v s y he) _

end
end RenewalQEC.Distance.Surface.Square.Splice
