import RenewalQEC.GPlanCost

/-! # G.5. Recovering the rows and internal checks of the layout -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I : Type} {m M : ℕ} {i : Axis M} {l : I} {u : Axis m}

def Plan.draw (D : Plan I m M) (f : Axis m → Bool) (a : Vector3 m)
    (s : Trial M) (x : I → Trial m) : Trial M :=
  (D.wire f a).emit (s,x)

variable (D : Plan I m M) (f g : Axis m → Bool) (a b : Vector3 m)
    (s : Trial M) (x y : I → Trial m)

theorem Plan.exterior (j : Axis M) (hj : j ∉ Set.range (place D.fits)) :
    (D.draw f a s x).1 (i,j) = s.1 (i,j) := by
  have h : D.column j = none := missing hj
  cases hi : D.row i <;>
    simp only [draw,Wiring.emit,wire,Wire.run,hold,origin,hi,h] <;> rfl

theorem Plan.interior (hi : D.row i = some (l,u)) (j : Axis m) :
    (D.draw f a s x).1 (i,place D.fits j) = (x l).1 (u,j) := by
  have hj : D.column (place D.fits j) = some j := located (place_inj D.fits) _
  simp only [draw,Wiring.emit,wire,Wire.run,hold,origin,hi,hj]
  rfl

theorem Plan.copied (hi : D.row i = some (l,u)) :
    copies D.fits (D.draw f a s x) (D.draw g b s y) i (x l) (y l) u :=
  ⟨fun j => ⟨D.interior f a s x hi j,D.interior g b s y hi j⟩,fun j hj =>
    (D.exterior f a s x j hj).trans (D.exterior g b s y j hj).symm⟩

theorem Plan.capped (hi : D.row i = none) :
    copies D.fits (D.draw f a s x) (D.draw g b s y) i (filler f) (filler g) 0 := by
  refine ⟨fun j => ?_,fun j hj =>
    (D.exterior f a s x j hj).trans (D.exterior g b s y j hj).symm⟩
  have hj : D.column (place D.fits j) = some j := located (place_inj D.fits) _
  simp only [draw,Wiring.emit,wire,Wire.run,hold,hi,hj]
  exact ⟨rfl,rfl⟩

variable {J : Fin (2*M)} {j : Fin (2*m)}

theorem Plan.noise_outside (K : Fin (M+1)) (hk : K ∉ Set.range (placeGroup D.fits J.val))
    (t : Fin 2) : (D.draw f a s x).2 ((J,K),t) = s.2 ((J,K),t) := by
  have he : D.group J K = none := missing hk
  cases h1 : D.gate J <;> cases h2 : D.border J <;>
    simp only [draw,Wiring.emit,wire,Wire.run,lock,readOrigin,h1,h2,he] <;> rfl

theorem Plan.noise_inside (hi : D.gate J = some (l,j)) (k : Fin (m+1)) (t : Fin 2) :
    (D.draw f a s x).2 ((J,placeGroup D.fits J.val k),t) = (x l).2 ((j,k),t) := by
  have hj : D.group J (placeGroup D.fits J.val k) = some k :=
    located (placeGroup_inj D.fits _) _
  have hb := D.clear J (by rw [hi]; simp)
  simp only [draw,Wiring.emit,wire,Wire.run,lock,readOrigin,hi,hj,hb]
  rfl

theorem Plan.read_copied (hi : D.gate J = some (l,j)) :
    copiesGate D.fits (D.draw f a s x) (D.draw g b s y) J (x l) (y l) j :=
  ⟨fun k t => ⟨D.noise_inside f a s x hi k t,D.noise_inside g b s y hi k t⟩,
    fun K hk t => (D.noise_outside f a s x K hk t).trans (D.noise_outside g b s y K hk t).symm⟩

theorem Plan.free (hi : D.gate J = none) (hb : D.border J = false)
    (k : Fin (M+1)) (t : Fin 2) : (D.draw f a s x).2 ((J,k),t) = s.2 ((J,k),t) := by
  cases he : D.group J k <;>
    simp only [draw,Wiring.emit,wire,Wire.run,lock,readOrigin,hi,hb,he] <;> rfl

theorem Plan.forced (hb : D.border J = true) (k : Fin (m+1)) (t : Fin 2) :
    (D.draw f a s x).2 ((J,placeGroup D.fits J.val k),t) = (a k).1 t := by
  have hj : D.group J (placeGroup D.fits J.val k) = some k :=
    located (placeGroup_inj D.fits _) _
  simp only [draw,Wiring.emit,wire,Wire.run,lock,hb,hj]
  rfl

end
end RenewalQEC.Distance.Surface.Square
