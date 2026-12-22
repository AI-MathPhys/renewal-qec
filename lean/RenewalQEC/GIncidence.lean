import RenewalQEC.GCutScale

/-! # G.5. Physical incidence bounds for nonbacktracking paths -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m : ℕ}

def close (R : ℕ) (u v : Pos m) :=
  u.1.val ≤ v.1.val+R ∧ v.1.val ≤ u.1.val+R ∧
  u.2.val ≤ v.2.val+R ∧ v.2.val ≤ u.2.val+R

theorem close_self (R : ℕ) (u : Pos m) : close R u u := by unfold close; omega

theorem close_symm {R : ℕ} {u v : Pos m} (h : close R u v) : close R v u :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem close_add {R S : ℕ} {u v z : Pos m} (h : close R u v) (h' : close S v z) :
    close (R+S) u z := by unfold close at *; omega

theorem near_gate {u v : Pos m} {g : Gate m} (h : touches g u) (h' : touches g v) :
    close 1 u v := by
  have hc := (bucket_iff _ _ _).mp h.2
  have hd := (bucket_iff _ _ _).mp h'.2
  have hr := h.1
  have hr' := h'.1
  simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at hr hr'
  unfold close; omega

open scoped Classical in
def adjacent (u : Pos m) := univ.filter fun g : Gate m => touches g u
open scoped Classical in
def incident (g : Gate m) := univ.filter fun u : Pos m => touches g u

theorem two_checks (u : Pos m) : (adjacent u).card ≤ 2 := by
  classical
  let f (g : Gate m) := decide (u.1 = g.1.castSucc)
  refine (card_le_card_of_injOn (t := (univ : Finset Bool)) f
    (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro g hg k hk he
  obtain ⟨hg1,hg2⟩ := (mem_filter.mp hg).2
  obtain ⟨hk1,hk2⟩ := (mem_filter.mp hk).2
  simp only [f,decide_eq_decide,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at he hg1 hk1
  have hi : g.1 = k.1 := Fin.ext (by omega)
  exact Prod.ext hi (hg2.symm.trans (by rw [hi,hk2]))

theorem four_sites (g : Gate m) : (incident g).card ≤ 4 := by
  classical
  let f (u : Pos m) := (decide (u.1 = g.1.castSucc),decide (u.2.val+g.1.val%2 = 2*g.2.val))
  refine (card_le_card_of_injOn (t := (univ : Finset (Bool × Bool))) f
    (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro u hu v hv he
  obtain ⟨hu1,hu2⟩ := (mem_filter.mp hu).2
  obtain ⟨hv1,hv2⟩ := (mem_filter.mp hv).2
  have hx := (bucket_iff _ _ _).mp hu2
  have hy := (bucket_iff _ _ _).mp hv2
  simp only [f,Prod.mk.injEq,decide_eq_decide,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    at he hu1 hv1
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem next_check {u : Pos m} {g : Gate m} (h : touches g u) :
    ((adjacent u).erase g).card ≤ 1 := by
  classical
  have hm : g ∈ adjacent u := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [card_erase_of_mem hm]
  have := two_checks u
  omega

theorem next_site {u : Pos m} {g : Gate m} (h : touches g u) :
    ((incident g).erase u).card ≤ 3 := by
  classical
  have hm : u ∈ incident g := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [card_erase_of_mem hm]
  have := four_sites g
  omega

end
end RenewalQEC.Distance.Surface.Square
