import RenewalQEC.GPlan

/-! # G.5. Legal data and readout maps for a fixed-width layout -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I : Type} {m M : ℕ} {p v q r c : ℝ}

def Plan.hold (D : Plan I m M) (f : Axis m → Bool) (u : Pos M) : Option (Site 2) :=
  match D.row u.1,D.column u.2 with
  | none,some j => some (flat 2 false,f j)
  | _,_ => none

def Plan.lock (D : Plan I m M) (v : Vector3 m) (u : Early M) : Option Bool :=
  match D.border u.1.1,D.group u.1.1 u.1.2 with
  | true,some j => some ((v j).1 u.2)
  | _,_ => none

def Plan.wire (D : Plan I m M) (f : Axis m → Bool) (a : Vector3 m) :
    Wiring M (fun _ : I => m) :=
  ⟨⟨D.origin,D.origin_inj,D.hold f⟩,⟨D.readOrigin,D.read_inj,D.lock a⟩⟩

theorem Plan.valid (D : Plan I m M) (f : Axis m → Bool) (a : Vector3 m)
    (ha : Affordable p v q r c) : (D.wire f a).validAt p v q r c := by
  refine ⟨⟨?_,?_⟩,⟨fun _ _ => rfl,?_⟩⟩
  · rintro ⟨i,j⟩ he
    change D.hold f (i,j) = none at he
    change dataWeight p v r (D.origin (i,j)) = _
    have outside (hj : D.column j = none) : j ≠ center M := by
      intro h
      rw [h,← place_center D.fits,Plan.column,located (place_inj D.fits)] at hj
      contradiction
    cases hj : D.column j with
    | none =>
      have h0 : D.origin (i,j) = .inl (i,j) := by cases hi : D.row i <;> simp [Plan.origin,hj,hi]
      rw [h0]
      simp [dataWeight,localLaw,outside hj]
    | some k =>
      cases hi : D.row i with
      | none => simp [Plan.hold,hi,hj] at he
      | some u =>
        obtain ⟨l,b⟩ := u
        have h0 : D.origin (i,j) = .inr ⟨l,(b,k)⟩ := by simp [Plan.origin,hj,hi]
        rw [h0]
        change localLaw p v r (b,k) = localLaw p v r (i,j)
        rw [locate_spec hj,place_law D.fits p v r b i k]
  · intro u z he
    change D.hold f u = some z at he
    unfold Plan.hold at he
    split at he
    · rw [← Option.some.inj he]
      exact ha.1 _ _ _
    contradiction
  · intro u z _
    exact ha.2 _

end
end RenewalQEC.Distance.Surface.Square
