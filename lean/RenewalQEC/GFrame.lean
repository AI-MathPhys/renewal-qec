import RenewalQEC.GTrail

/-! # G.5. A deterministic source frame and square neighbourhoods -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m : ℕ}

def frame (m : ℕ) : Finset (Pos m) :=
  univ.image (fun j => (0,j)) ∪ univ.image (fun i => (i,center m))

theorem frame_mem {u : Pos m} :
    u ∈ frame m ↔ u.1 = 0 ∨ u.2 = center m := by
  obtain ⟨i,j⟩ := u
  simp [frame,eq_comm]

theorem frame_size (m : ℕ) : (frame m).card ≤ 2*side m := by
  unfold frame
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  simp [side,two_mul]

open scoped Classical in
def box (R : ℕ) (u : Pos m) := univ.filter fun v => close R u v

theorem box_mem {R : ℕ} {u v : Pos m} : v ∈ box R u ↔ close R u v := by
  classical
  simp [box]

theorem box_count (R : ℕ) (u : Pos m) : (box R u).card ≤ (2*R+1)^2 := by
  let f (v : Pos m) := (v.1.val+R-u.1.val,v.2.val+R-u.2.val)
  let a := range (2*R+1)
  refine (card_le_card_of_injOn (t := a ×ˢ a) f ?_ ?_).trans (by simp [a,sq])
  · intro v hv
    have := box_mem.mp hv
    simp only [a,mem_coe,mem_product,mem_range,f]
    unfold close at *; omega
  · intro v hv w hw he
    have h1 := box_mem.mp hv
    have h2 := box_mem.mp hw
    simp only [f,Prod.mk.injEq] at he
    unfold close at *
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def zone (R : ℕ) (S : Finset (Pos m)) := S.biUnion (box R)

theorem zone_mem {R : ℕ} {S : Finset (Pos m)} {u : Pos m} :
    u ∈ zone R S ↔ ∃ v ∈ S, close R v u := by
  simp [zone,box_mem]

theorem zone_count (R : ℕ) (S : Finset (Pos m)) :
    (zone R S).card ≤ S.card*(2*R+1)^2 := by
  refine card_biUnion_le.trans ((sum_le_sum fun i _ => box_count R i).trans ?_)
  simp

theorem linked_outside {s : Pair m} {u : Pos m} {L : ℕ} {S : Finset (Pos m)}
    (hf : frame m ⊆ S) (h : Linked s u) (hu : u ∉ zone (2*L) S) :
    ∃ v ∈ zone (2*L+1) S, v ∉ zone (2*L) S ∧ Linked s v := by
  induction h with
  | seed h0 _ => exact False.elim (hu (zone_mem.mpr ⟨_,hf (frame_mem.mpr h0),close_self _ _⟩))
  | @next x y g hl ha hb hd ih =>
    by_cases hx : x ∈ zone (2*L) S
    · obtain ⟨v,hv,he⟩ := zone_mem.mp hx
      exact ⟨y,zone_mem.mpr ⟨v,hv,close_add he (near_gate ha hb)⟩,hu,.next hl ha hb hd⟩
    exact ih hx

theorem far_rank {s : Pair m} {u : Pos m} {L : ℕ} {S : Finset (Pos m)}
    (hf : frame m ⊆ S) (h : Linked s u) (hu : u ∉ zone (2*L) S) : L < rank s u := by
  obtain ⟨_,v,hv,he⟩ := from_source (rank_route h)
  by_contra! hh
  refine hu (zone_mem.mpr ⟨v,hf (frame_mem.mpr hv),?_⟩)
  unfold close at *
  omega

end
end RenewalQEC.Distance.Surface.Square
