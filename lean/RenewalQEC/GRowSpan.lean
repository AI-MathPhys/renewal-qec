import RenewalQEC.GSpokeMask
import RenewalQEC.GTrail

/-! # G.5. Full visited-row intervals for nonbacktracking paths -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def spanSet (u : Pos m) {n : ℕ} (x : Fin n → Pos m) :=
  insert u (univ.image x)

theorem span_step (u v : Pos m) {n : ℕ} (x : Fin n → Pos m) :
    spanSet u (Fin.cons v x) = insert u (spanSet v x) := by
  have he : univ.image (Fin.cons v x : Fin (n+1) → Pos m) = spanSet v x := by
    ext y
    simp only [spanSet,mem_insert,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i,by simp⟩
    rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    exact ⟨i.succ,by simp⟩
  rw [spanSet,he]

theorem trail_span {n : ℕ} {u : Pos m} {prev : Option (Gate m)} {x : Fin n → Pos m}
    (hx : x ∈ trails u prev n) :
    ∃ a b : ℕ, b-a ≤ n+1 ∧ ∀ y ∈ spanSet u x, a ≤ y.1.val ∧ y.1.val < b := by
  induction n generalizing u prev with
  | zero =>
    refine ⟨u.1.val,u.1.val+1,by omega,?_⟩
    simp [spanSet]
  | succ n ih =>
    rw [trails] at hx
    obtain ⟨g,hg,ht⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,hm⟩ := mem_biUnion.mp ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    have hu : g ∈ adjacent u := by
      cases prev with
      | none => exact hg
      | some _ => exact (mem_erase.mp hg).2
    have he := near_gate (u := u) (v := v) (g := g)
      (mem_filter.mp hu).2 (mem_filter.mp (mem_erase.mp hv).2).2
    unfold close at he
    obtain ⟨a,b,hb,hs⟩ := ih hw
    have hv' := hs v (mem_insert_self _ _)
    refine ⟨min a u.1.val,max b (u.1.val+1),by omega,?_⟩
    rw [span_step]
    intro y hy
    rcases mem_insert.mp hy with h|h
    · subst y; omega
    have := hs y h
    omega

end
end RenewalQEC.Distance.Surface.Square.Column
