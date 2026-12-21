import RenewalQEC.LinearCorrelatedPairsCSS

/-! # A.6. When the common pair class follows from the code parameters -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Cosets

variable {n r : ℕ} (C : CSSCode n r)


theorem parity (hs : Fintype.card C.LogicalClass = 2)
    (he : ∀ s ∈ C.stabX, s.card % 2 = 0)
    {a b : Finset (Fin n)} (h : C.syndrome a = C.syndrome b) :
    symmDiff a b ∈ C.stabX ↔ a.card % 2 = b.card % 2 := by
  constructor
  · intro hm
    have h0 := he _ hm
    rw [card_symmDiff_mod_two] at h0
    omega
  intro hp
  have hk := (C.syndrome_eq_iff_symmDiff_inKer a b).mp h
  have hu : ({C.zeroClass,C.barLClass} : Finset C.LogicalClass) = Finset.univ :=
    Finset.eq_univ_of_card _ ((Finset.card_pair C.barLClass_ne_zeroClass.symm).trans hs.symm)
  have hmem : C.classOf _ hk ∈ ({C.zeroClass,C.barLClass} : Finset C.LogicalClass) := by
    rw [hu]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with hz | hL
  · exact (C.classOf_eq_zeroClass_iff hk).mp hz
  · have h0 := he _ ((C.classOf_eq_iff hk C.minLogical_inKer).mp hL)
    rw [card_symmDiff_mod_two,C.minLogical_card] at h0
    have h1 := card_symmDiff_mod_two a b
    omega

theorem automatic (hs : Fintype.card C.LogicalClass = 2)
    (he : ∀ s ∈ C.stabX, s.card % 2 = 0)
    {E : Finset (Finset (Fin n))} (hE : ∀ e ∈ E, e.card = 2)
    {e₀ : Finset (Fin n)} (he₀ : e₀ ∈ E) {u : Fin n}
    (hk : C.inKer (symmDiff e₀ {u})) :
    ∀ e ∈ E, C.syndrome e = C.syndrome {u} → symmDiff e e₀ ∈ C.stabX := by
  intro e h hsyn
  exact (parity C hs he (hsyn.trans ((C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hk).symm)).mpr
    (by rw [hE e h,hE e₀ he₀])

end Cosets

end
end RenewalQEC.Methods
