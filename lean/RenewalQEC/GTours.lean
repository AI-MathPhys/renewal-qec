import RenewalQEC.GFrame

/-! # G.5. A bounded description of connected sets of path roots

An inserted root costs two steps by a detour from its parent and back.
The walk description counts sets without charging an ordering factorial. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m R n : ℕ} {S : Finset (Pos m)} {u v w : Pos m}

def tours (R : ℕ) (u : Pos m) : ℕ → Finset (Finset (Pos m))
  | 0 => {{u}}
  | k+1 => (box R u).biUnion fun v => (tours R v k).image (insert u)

theorem tour_step (h : close R u v) (ht : S ∈ tours R v n) :
    insert u S ∈ tours R u (n+1) := by
  rw [tours]
  exact mem_biUnion.mpr ⟨v,box_mem.mpr h,mem_image.mpr ⟨S,ht,rfl⟩⟩

theorem tour_start (h : S ∈ tours R u n) : u ∈ S := by
  cases n with
  | zero => simp [tours] at h; simp [h]
  | succ n =>
    rw [tours] at h
    obtain ⟨v,_,he⟩ := mem_biUnion.mp h
    obtain ⟨T,_,rfl⟩ := mem_image.mp he
    exact mem_insert_self _ _

theorem tour_pad (h : S ∈ tours R u n) {k : ℕ} (hk : n ≤ k) :
    S ∈ tours R u k := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ _ _ ih =>
    simpa only [insert_eq_of_mem (tour_start h)] using tour_step (close_self R u) ih

theorem detour (ht : S ∈ tours R u n) (hv : v ∈ S) (hc : close R v w) :
    insert w S ∈ tours R u (n+2) := by
  induction n generalizing S u with
  | zero =>
    simp [tours] at ht
    subst S
    obtain rfl := mem_singleton.mp hv
    have hh := tour_step hc (tour_step (close_symm hc)
      (show ({v} : Finset _) ∈ tours R v 0 by simp [tours]))
    simpa [Finset.insert_comm] using hh
  | succ n ih =>
    by_cases he : v = u
    · subst v
      have hh := tour_step hc (tour_step (close_symm hc) ht)
      rwa [Finset.insert_comm,insert_eq_of_mem hv] at hh
    rw [tours] at ht
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp ht
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    have h' := ih hT ((mem_insert.mp hv).resolve_left he)
    rw [Finset.insert_comm]
    exact tour_step (box_mem.mp ha) h'

theorem tour_count (R n : ℕ) (u : Pos m) : (tours R u n).card ≤ ((2*R+1)^2)^n := by
  induction n generalizing u with
  | zero => simp [tours]
  | succ n ih =>
    rw [tours]
    refine card_biUnion_le.trans ((sum_le_sum fun v _ => card_image_le.trans (ih v)).trans ?_)
    rw [sum_const,smul_eq_mul,pow_succ' _ n]
    exact Nat.mul_le_mul_right _ (box_count _ _)

end
end RenewalQEC.Distance.Surface.Square
