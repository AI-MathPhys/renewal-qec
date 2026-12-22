import RenewalQEC.GColumnRatio

/-! # G.5. Disagreement components and the switching map

Start with two independent draws conditioned on the same record and
opposite labels. Swap the parts outside the source components. We will
retain the original left draw and the switched right draw as a coupling.
Noise belongs to the check at which it is applied. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {m : ℕ}

abbrev Pair (m : ℕ) := Trial m × Trial m

def touches (g : Gate m) (u : Pos m) :=
  (u.1 = g.1.castSucc ∨ u.1 = g.1.succ) ∧ bucket g.1 u.2 = g.2

def differs (s : Pair m) (u : Pos m) := s.1.1 u ≠ s.2.1 u

inductive Linked (s : Pair m) : Pos m → Prop where
  | seed {u} : (u.1 = 0 ∨ u.2 = center m) → differs s u → Linked s u
  | next {u v} {g : Gate m} : Linked s u → touches g u → touches g v →
      differs s v → Linked s v

theorem linked_diff {s : Pair m} {u : Pos m} (h : Linked s u) : differs s u := by
  cases h <;> assumption

theorem linked_mono {s r : Pair m} (h : ∀ u, differs s u → differs r u)
    {u : Pos m} (hu : Linked s u) : Linked r u := by
  induction hu with
  | seed h0 hd => exact .seed h0 (h _ hd)
  | next _ ha hb hd ih => exact .next ih ha hb (h _ hd)

def live (s : Pair m) (g : Gate m) := ∃ u, touches g u ∧ Linked s u

open scoped Classical in
def mix (s : Pair m) : Pair m :=
  ((fun u => if Linked s u then s.1.1 u else s.2.1 u,
    fun i => if live s i.1 then s.1.2 i else s.2.2 i),
   (fun u => if Linked s u then s.2.1 u else s.1.1 u,
    fun i => if live s i.1 then s.2.2 i else s.1.2 i))

theorem mix_diff (s : Pair m) (u : Pos m) : differs (mix s) u ↔ differs s u := by
  by_cases h : Linked s u
  · simp [mix,differs,h]
  · simp only [mix,differs,if_neg h,ne_comm]

theorem mix_linked (s : Pair m) (u : Pos m) : Linked (mix s) u ↔ Linked s u :=
  ⟨linked_mono (fun i => (mix_diff s i).mp),linked_mono (fun i => (mix_diff s i).mpr)⟩

theorem mix_live (s : Pair m) (g : Gate m) : live (mix s) g ↔ live s g := by
  simp only [live,mix_linked]

theorem mix_twice : Function.Involutive (@mix m) := by
  intro s
  classical
  have e (r : Pair m) (u : Pos m) (h : Linked r u ↔ Linked s u) :
      (if Linked r u then (mix s).1.1 u else (mix s).2.1 u) = s.1.1 u ∧
      (if Linked r u then (mix s).2.1 u else (mix s).1.1 u) = s.2.1 u := by
    by_cases hu : Linked s u <;> simp [mix,h,hu]
  have f (r : Pair m) (i : Early m) (h : live r i.1 ↔ live s i.1) :
      (if live r i.1 then (mix s).1.2 i else (mix s).2.2 i) = s.1.2 i ∧
      (if live r i.1 then (mix s).2.2 i else (mix s).1.2 i) = s.2.2 i := by
    by_cases hi : live s i.1 <;> simp [mix,h,hi]
  exact Prod.ext (Prod.ext (funext fun u => (e _ u (mix_linked s u)).1)
    (funext fun i => (f _ i (mix_live s i.1)).1))
    (Prod.ext (funext fun u => (e _ u (mix_linked s u)).2)
    (funext fun i => (f _ i (mix_live s i.1)).2))

def coupled (s : Pair m) : Pair m := (s.1,(mix s).2)

theorem coupled_diff (s : Pair m) (u : Pos m) :
    differs (coupled s) u ↔ Linked s u := by
  by_cases hu : Linked s u
  · exact iff_of_true (by simpa only [coupled,differs,mix,if_pos hu] using linked_diff hu) hu
  · simp [coupled,differs,mix,hu]

theorem connected (s : Pair m) (u : Pos m) :
    differs (coupled s) u → Linked (coupled s) u := by
  intro h
  have hh := (coupled_diff s _).mp h
  clear h
  induction hh with
  | seed h0 hd => exact .seed h0 ((coupled_diff s _).mpr (.seed h0 hd))
  | next h1 ha hb hd ih => exact .next ih ha hb ((coupled_diff s _).mpr (.next h1 ha hb hd))

end
end RenewalQEC.Distance.Surface.Square
