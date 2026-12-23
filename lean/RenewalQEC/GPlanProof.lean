import RenewalQEC.GPlanRules

/-! # G.5. Assembling the local layout rules into both physical placements -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I : Type} {m M : ℕ} {c : Choice m} {D : Plan I m M}
    {f : Axis m → Bool} {x y : I → Trial m} {J : Fin (2*M)}

theorem seam.emit (h : seam D c J)
    (hf : ∀ i, stripe f i = fun k => (c.2.1 k).2)
    (hx : ∀ l, report c.1.1 c.1.2 (x l) = shifted c (y l)) (s : Trial M)
    (k : Fin (M+1)) (t : TimeSlot) :
    observedBits ((D.first c).emit (s,x)) (J,k) t =
      observedBits ((D.second c f).emit (s,y)) (J,k) t := by
  obtain ⟨hg,hb,v,hl,hr⟩ := h
  refine adjacent_join (hl.emit hf hx s) (hr.emit hf hx s) ?_ k t
  intro K u
  exact (D.free (fun _ => false) (blank c.2.1) s x hg hb K u).trans
    (D.free f c.2.1 s y hg hb K u).symm

theorem transition.emit (h : transition D c J)
    (hf : ∀ i, stripe f i = fun k => (c.2.1 k).2)
    (hx : ∀ l, report c.1.1 c.1.2 (x l) = shifted c (y l)) (s : Trial M)
    (k : Fin (M+1)) (t : TimeSlot) :
    observedBits ((D.first c).emit (s,x)) (J,k) t =
      observedBits ((D.second c f).emit (s,y)) (J,k) t := by
  obtain ⟨hb,hor⟩ := h
  have he : joinRead D.fits ((D.first c).emit (s,x)) ((D.second c f).emit (s,y))
      J (blank c.2.1) c.2.1 := by
    refine ⟨fun K u => ?_,fun K hK u => ?_⟩
    · exact congrArg₂ xor (D.forced (fun _ => false) (blank c.2.1) s x hb K u)
        (D.forced f c.2.1 s y hb K u)
    exact (D.noise_outside (fun _ => false) (blank c.2.1) s x K hK u).trans
      (D.noise_outside f c.2.1 s y K hK u).symm
  rcases hor with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact he.correct (fun _ => rfl) (hl.emit hf hx s) (hr.emit hf hx s) k t
  have he' : joinRead D.fits ((D.first c).emit (s,x)) ((D.second c f).emit (s,y))
      J c.2.1 (blank c.2.1) := by
    refine ⟨fun K u => ?_,he.2⟩
    rw [he.1]
    exact Bool.xor_comm _ _
  exact he'.correct (fun _ => rfl) (hl.emit hf hx s) (hr.emit hf hx s) k t

theorem follows.agrees (h : follows D c) (ha : odd c.2.1) (hb : odd c.2.2)
    (hf : ∀ i, stripe f i = fun k => (c.2.1 k).2)
    (hx : ∀ l, report c.1.1 c.1.2 (x l) = shifted c (y l)) (s : Trial M) :
    outcome ((D.second c f).emit (s,y)) = opposite (outcome ((D.first c).emit (s,x))) := by
  obtain ⟨⟨j,v,hv⟩,hd⟩ := h
  refine Prod.ext ?_ (top_flip ((hv.emit hf hx s).oddRow (hv.oddVector ha hb)))
  funext g t
  obtain ⟨i,k⟩ := g
  symm
  rcases hd i with he|he|he
  · exact he.emit f hx s k t
  · exact he.emit hf hx s k t
  exact he.emit hf hx s k t

variable {p v w q r d : ℝ} {N : ℕ}

theorem plan_placement (T : Block p v w q r) (L : Plan I T.width M)
    (hl : follows L T.cut) (hn : L.budget ≤ N)
    (ha : Affordable p v q r d) (hb : Affordable p w q r d) :
    Nonempty (Placement (fun _ : I => T) M N d) := by
  obtain ⟨u,hu⟩ := cap_solution T.cut.2.1
  exact ⟨⟨L.first T.cut,L.second T.cut u,L.valid _ _ ha,L.valid _ _ hb,
    (L.cost _ _).trans hn,(L.cost _ _).trans hn,
    fun _ _ hx => hl.agrees T.top T.bottom hu hx⟩⟩

end
end RenewalQEC.Distance.Surface.Square
