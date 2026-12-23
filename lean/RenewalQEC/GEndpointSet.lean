import RenewalQEC.GShiftCover
import RenewalQEC.GAssigned

/-! # G.5. Counting all contact masks affected by a family of trails -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def incidentSet (C : Family m) :=
  univ.filter fun i : Fin (2*m) => ∃ t, (spoke (i,t)).val ∈ sites C

theorem good_off {C : Family m} (h : good C) : off (sites C) := by
  intro u hu
  obtain ⟨s,hs,hz⟩ := sites_mem.mp hu
  exact (h.1 s hs).1 u hz

theorem loose_count {C : Family m} (h : good C) :
    (looseSet (sites C)).card ≤ 2*C.card := by
  have he : looseSet (sites C) ⊆ C.biUnion looseSet := by
    intro u hu
    obtain ⟨hs,hl⟩ := mem_filter.mp hu
    obtain ⟨c,hc,hv⟩ := sites_mem.mp hs
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hv,hl⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (s := C) (fun c hc => (h.1 c hc).2.1)).trans_eq ?_
  simp [mul_comm]

theorem incident_count {C : Family m} (h : good C) :
    (incidentSet C).card ≤ 2*C.card := by
  let f (i : Fin (2*m)) := if h : ∃ t, (spoke (i,t)).val ∈ sites C then h.choose else false
  have hf (i) (hi : i ∈ incidentSet C) : (spoke (i,f i)).val ∈ sites C := by
    have he := (mem_filter.mp hi).2
    rw [show f i = he.choose from dif_pos he]
    exact he.choose_spec
  refine le_trans ?_ (loose_count h)
  refine card_le_card_of_injOn (fun i => (spoke (i,f i)).val) ?_ ?_
  · exact fun i hi => mem_filter.mpr ⟨hf i hi,contact_loose _ i (spoke_touches i _)⟩
  intro i _ j _ he
  exact congrArg (fun p : Fin (2*m) × Bool => p.1) (spoke_inj (Subtype.ext he))

theorem sites_size {C : Family m} (h : good C) : (sites C).card = ∑ c ∈ C, c.card :=
  card_biUnion h.2

theorem shift_support (C : Family m) (e : Finset (Axis m)) (i : Axis m)
    (h : rowShift (sites C) e i = true) : i ∈ e ∨ ∃ u ∈ sites C, u.1 = i := by
  by_contra! hn
  obtain ⟨hi,hu⟩ := hn
  have he : cross (sites C) i = 1 := prod_eq_one fun u h => if_neg (hu u h)
  have hh := shift_sign (sites C) e i
  rw [h,he,if_neg hi] at hh
  norm_num [paritySign] at hh

end
end RenewalQEC.Distance.Surface.Square.Column
