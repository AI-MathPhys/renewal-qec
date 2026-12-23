import RenewalQEC.GPlanEmit

/-! # G.5. A finite set of local layout rules for a run of reflected copies -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I : Type} {m M : ℕ}

def endpoint (D : Plan I m M) (c : Choice m) (A : Axis M) (J : ℕ) (v : Vector3 m) :=
  (D.row A = none ∧ v = blank c.2.1) ∨
  (∃ l, D.row A = some (l,c.1.1) ∧ aligned m M (low c.1.1) J ∧ v = c.2.1) ∨
  (∃ l, D.row A = some (l,c.1.2) ∧ aligned m M c.1.2.val J ∧ v = c.2.2)

def internal (D : Plan I m M) (c : Choice m) (J : Fin (2*M)) :=
  ∃ l i, D.gate J = some (l,i) ∧ c.1.1.val ≤ i.val ∧ i.val < c.1.2.val ∧
    aligned m M i.val J.val ∧
    ((D.row J.castSucc = some (l,i.castSucc) ∧ D.row J.succ = some (l,i.succ)) ∨
     (D.row J.castSucc = some (l,i.succ) ∧ D.row J.succ = some (l,i.castSucc)))

def seam (D : Plan I m M) (c : Choice m) (J : Fin (2*M)) :=
  D.gate J = none ∧ D.border J = false ∧
    ∃ v, endpoint D c J.castSucc J.val v ∧ endpoint D c J.succ J.val v

def transition (D : Plan I m M) (c : Choice m) (J : Fin (2*M)) :=
  D.border J = true ∧
    ((endpoint D c J.castSucc J.val (blank c.2.1) ∧ endpoint D c J.succ J.val c.2.1) ∨
     (endpoint D c J.castSucc J.val c.2.1 ∧ endpoint D c J.succ J.val (blank c.2.1)))

def follows (D : Plan I m M) (c : Choice m) :=
  (∃ j v, endpoint D c 0 j v) ∧
  ∀ J, internal D c J ∨ seam D c J ∨ transition D c J

def Plan.first (D : Plan I m M) (c : Choice m) := D.wire (fun _ => false) (blank c.2.1)
def Plan.second (D : Plan I m M) (c : Choice m) (f : Axis m → Bool) := D.wire f c.2.1

variable {c : Choice m} {D : Plan I m M} {f : Axis m → Bool} {x y : I → Trial m}

theorem endpoint.oddVector {A : Axis M} {J : ℕ} {v : Vector3 m}
    (h : endpoint D c A J v) (ha : odd c.2.1) (hb : odd c.2.2) : odd v := by
  rcases h with ⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩
  · exact blank_odd _ ha
  · exact ha
  exact hb

theorem endpoint.emit {A : Axis M} {J : ℕ} {v : Vector3 m}
    (h : endpoint D c A J v)
    (hf : ∀ i, stripe f i = fun k => (c.2.1 k).2)
    (hx : ∀ l, report c.1.1 c.1.2 (x l) = shifted c (y l)) (s : Trial M) :
    carries D.fits ((D.first c).emit (s,x)) ((D.second c f).emit (s,y)) A J v := by
  rcases h with ⟨ha,rfl⟩|⟨l,ha,hj,rfl⟩|⟨l,ha,hj,rfl⟩
  · exact cap_carries hf (D.capped _ f (blank c.2.1) c.2.1 s x y ha) J
  · exact (D.copied (fun _ => false) f (blank c.2.1) c.2.1 s x y ha).carry hj
      (paired_flux (hx l)).1
  exact (D.copied (fun _ => false) f (blank c.2.1) c.2.1 s x y ha).carry hj
    (paired_flux (hx l)).2.1

theorem internal.emit {J : Fin (2*M)} (h : internal D c J) (f : Axis m → Bool)
    (hx : ∀ l, report c.1.1 c.1.2 (x l) = shifted c (y l)) (s : Trial M)
    (k : Fin (M+1)) (t : TimeSlot) :
    observedBits ((D.first c).emit (s,x)) (J,k) t =
      observedBits ((D.second c f).emit (s,y)) (J,k) t := by
  obtain ⟨l,i,hg,hl,hr,ha,he⟩ := h
  have hv := D.read_copied (fun _ => false) f (blank c.2.1) c.2.1 s x y hg
  refine hv.inner ha ?_ (hx l) hl hr k t
  rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact .inl ⟨D.copied _ _ _ _ _ _ _ h1,D.copied _ _ _ _ _ _ _ h2⟩
  exact .inr ⟨D.copied _ _ _ _ _ _ _ h1,D.copied _ _ _ _ _ _ _ h2⟩

end
end RenewalQEC.Distance.Surface.Square
