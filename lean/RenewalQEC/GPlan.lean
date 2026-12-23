import RenewalQEC.GRepeat
import RenewalQEC.GFiller

/-! # G.5. Compiling a vertical layout into distinct physical input coordinates -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I A B : Type} {m M : ℕ}

def locate (u : A → B) (j : B) : Option A :=
  if hj : j ∈ Set.range u then some hj.choose else none

theorem located {u : A → B} (hu : Function.Injective u) (j : A) :
    locate u (u j) = some j := by
  have hj := Set.mem_range_self (f := u) j
  rw [locate,dif_pos hj,hu hj.choose_spec]

theorem missing {u : A → B} {j : B} (hj : j ∉ Set.range u) : locate u j = none := by
  rw [locate,dif_neg hj]

theorem locate_spec {u : A → B} {j : B} {k : A} (h : locate u j = some k) : j = u k := by
  unfold locate at h
  split at h
  · rename_i hj
    rw [← Option.some.inj h]; exact hj.choose_spec.symm
  contradiction

def uniqueAt (f : A → Option B) : Prop :=
  ∀ ⦃a b j⦄, f a = some j → f b = some j → a = b

structure Plan (I : Type) (m M : ℕ) where
  fits : m ≤ M
  row : Axis M → Option (I × Axis m)
  gate : Fin (2*M) → Option (I × Fin (2*m))
  border : Fin (2*M) → Bool
  rows : uniqueAt row
  gates : uniqueAt gate
  clear : ∀ i, gate i ≠ none → border i = false

def Plan.column (D : Plan I m M) := locate (place D.fits)
def Plan.group (D : Plan I m M) (i : Fin (2*M)) := locate (placeGroup D.fits i.val)

def Plan.origin (D : Plan I m M) (p : Pos M) : DataPin M (fun _ : I => m) :=
  match D.row p.1,D.column p.2 with
  | some (l,i), some j => .inr ⟨l,(i,j)⟩
  | _,_ => .inl p

def Plan.readOrigin (D : Plan I m M) (p : Early M) : ReadPin M (fun _ : I => m) :=
  match D.gate p.1.1,D.group p.1.1 p.1.2 with
  | some (l,i), some j => .inr ⟨l,((i,j),p.2)⟩
  | _,_ => .inl p

theorem Plan.origin_inj (D : Plan I m M) : Function.Injective D.origin := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [Plan.origin] at h
  split at h <;> split at h <;> try contradiction
  all_goals simp only [Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,
    Sigma.mk.injEq,heq_eq_eq] at h
  · rename_i ha hb _ _ k v l hc hd
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact Prod.ext (D.rows ha hc) ((locate_spec hb).trans (locate_spec hd).symm)
  exact Prod.ext h.1 h.2

theorem Plan.read_inj (D : Plan I m M) : Function.Injective D.readOrigin := by
  rintro ⟨⟨a,b⟩,s⟩ ⟨⟨c,d⟩,t⟩ h
  simp only [Plan.readOrigin] at h
  split at h <;> split at h <;> try contradiction
  all_goals simp only [Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,
    Sigma.mk.injEq,heq_eq_eq] at h
  · rename_i ha hb _ _ k v l hc hd
    obtain ⟨rfl,⟨rfl,rfl⟩,rfl⟩ := h
    have he := D.gates ha hc
    subst c
    exact Prod.ext (Prod.ext rfl ((locate_spec hb).trans (locate_spec hd).symm)) rfl
  exact Prod.ext (Prod.ext h.1.1 h.1.2) h.2

end
end RenewalQEC.Distance.Surface.Square
