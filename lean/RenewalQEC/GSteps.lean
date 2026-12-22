import RenewalQEC.GIncidence

/-! # G.5. Distance from the sources in the disagreement graph -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m : ℕ}

inductive Route (s : Pair m) : Pos m → ℕ → Prop where
  | start {u} : (u.1 = 0 ∨ u.2 = center m) → differs s u → Route s u 0
  | step {u v n} {g : Gate m} : Route s u n → touches g u → touches g v →
      differs s v → Route s v (n+1)

variable {s : Pair m} {u : Pos m}

theorem routed (h : Linked s u) : ∃ n, Route s u n := by
  induction h with
  | seed hu hd => exact ⟨0,.start hu hd⟩
  | next _ hx hy hd ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,.step hn hx hy hd⟩

theorem from_source {n : ℕ} (h : Route s u n) :
    Linked s u ∧ ∃ v : Pos m, (v.1 = 0 ∨ v.2 = center m) ∧ close n u v := by
  induction h with
  | @start z hu hd => exact ⟨.seed hu hd,z,hu,close_self _ _⟩
  | step _ hx hy hd ih =>
    obtain ⟨hl,z,hz,he⟩ := ih
    exact ⟨.next hl hx hy hd,z,hz,close_symm (close_add (close_symm he) (near_gate hx hy))⟩

open scoped Classical in
def rank (s : Pair m) (u : Pos m) : ℕ :=
  if h : Linked s u then Nat.find (routed h) else 0

theorem rank_route (h : Linked s u) : Route s u (rank s u) := by
  classical
  rw [rank,dif_pos h]
  exact Nat.find_spec (routed h)

theorem rank_le {n : ℕ} (h : Route s u n) : rank s u ≤ n := by
  classical
  rw [rank,dif_pos (from_source h).1]
  exact Nat.find_min' _ h

theorem positive_bulk (h : Linked s u) (hp : 0 < rank s u) : u.2 ≠ center m := by
  intro he
  exact (not_le.mpr hp) (rank_le (.start (.inr he) (linked_diff h)))

theorem predecessor (h : Linked s u) (hp : 0 < rank s u) :
    ∃ g v, touches g u ∧ touches g v ∧ Linked s v ∧ rank s v + 1 = rank s u ∧
      ∀ z, touches g z → differs s z → rank s v ≤ rank s z := by
  have he := rank_route h
  generalize hn : rank s u = n at he
  cases he with
  | start => omega
  | @step v u k g hv h1 h2 hd =>
    have hl := (from_source hv).1
    have hh (z : Pos m) (hz : touches g z) (hz' : differs s z) : k ≤ rank s z := by
      have hr := rank_route (Linked.next hl h1 hz hz')
      have := rank_le (Route.step hr hz h2 hd)
      omega
    have hx := rank_le hv
    exact ⟨g,v,h2,h1,hl,by have := hh v h1 (linked_diff hl); omega,
      fun z hz he => hx.trans (hh z hz he)⟩

end
end RenewalQEC.Distance.Surface.Square
