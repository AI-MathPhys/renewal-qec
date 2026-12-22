import RenewalQEC.GSteps

/-! # G.5. Counting and extracting nonbacktracking bulk paths -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m : ℕ}

/-- Enumerate L sites *after* a root. An empty incoming check leaves both
directions available on the first step. -/
def exits (u : Pos m) : Option (Gate m) → Finset (Gate m)
  | none => adjacent u
  | some g => (adjacent u).erase g

def trails (u : Pos m) (prev : Option (Gate m)) : (L : ℕ) → Finset (Fin L → Pos m)
  | 0 => {Fin.elim0}
  | n+1 => (exits u prev).biUnion fun g =>
      ((incident g).erase u).biUnion fun v =>
        (trails v (some g) n).image (fun x => Fin.cons v x)

theorem trail_step (n : ℕ)
    (ih : ∀ (v : Pos m) (g : Gate m), touches g v → (trails v (some g) n).card ≤ 3^n)
    (u : Pos m) (prev : Option (Gate m)) :
    (trails u prev (n+1)).card ≤ (exits u prev).card*3^(n+1) := by
  classical
  rw [trails]
  refine card_biUnion_le.trans ?_
  trans ∑ _g ∈ exits u prev, 3^(n+1)
  · refine sum_le_sum fun g hg => card_biUnion_le.trans ?_
    have hx : g ∈ adjacent u := by
      cases prev with
      | none => exact hg
      | some _ => exact (mem_erase.mp hg).2
    have he := (mem_filter.mp hx).2
    trans ∑ _v ∈ (incident g).erase u, 3^n
    · refine sum_le_sum fun v hv => card_image_le.trans ?_
      exact ih v g (mem_filter.mp (mem_erase.mp hv).2).2
    · rw [sum_const,smul_eq_mul,pow_succ']
      exact Nat.mul_le_mul_right _ (next_site he)
  · simp

theorem trail_count (u : Pos m) (n : ℕ) : (trails u none n).card ≤ 2*3^n := by
  have ih (k : ℕ) (v : Pos m) (g : Gate m) (h : touches g v) :
      (trails v (some g) k).card ≤ 3^k := by
    induction k generalizing g v with
    | zero => simp [trails]
    | succ k h' =>
      refine (trail_step k h' v (some g)).trans ?_
      simpa using Nat.mul_le_mul_right (3^(k+1)) (next_check h)
  cases n with
  | zero => simp [trails]
  | succ n => exact (trail_step n (ih n) u none).trans (Nat.mul_le_mul_right _ (two_checks u))

def ready (s : Pair m) (u : Pos m) : Option (Gate m) → Prop
  | none => True
  | some g => ∀ z, touches g z → differs s z → rank s u ≤ rank s z

theorem extract (s : Pair m) (L : ℕ) (u : Pos m) (prev : Option (Gate m))
    (hr : ready s u prev) (h : Linked s u) (hd : L < rank s u) :
    ∃ x ∈ trails u prev L, ∀ j : Fin L,
      Linked s (x j) ∧ rank s (x j) + (j.val+1) = rank s u ∧ close L u (x j) := by
  classical
  induction L generalizing u prev with
  | zero => exact ⟨Fin.elim0,by simp [trails],fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨g,v,hu,hv,hl,he,hm⟩ := predecessor h (by omega)
    have hg : g ∈ exits u prev := by
      have hx : g ∈ adjacent u := mem_filter.mpr ⟨mem_univ _,hu⟩
      cases prev with
      | none => exact hx
      | some k =>
        refine mem_erase.mpr ⟨?_,hx⟩
        rintro rfl
        have := hr v hv (linked_diff hl)
        omega
    have hvu : v ≠ u := by rintro rfl; omega
    obtain ⟨x,hx,hj⟩ := ih v (some g) hm hl (by omega)
    refine ⟨Fin.cons v x,?_,?_⟩
    · rw [trails]
      exact mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨v,mem_erase.mpr
        ⟨hvu,mem_filter.mpr ⟨mem_univ _,hv⟩⟩,mem_image.mpr ⟨x,hx,rfl⟩⟩⟩
    · intro j
      have hi := near_gate hu hv
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero,Fin.val_zero,zero_add]
        exact ⟨hl,he,by unfold close at *; omega⟩
      | succ j =>
        simp only [Fin.cons_succ,Fin.val_succ]
        obtain ⟨h1,h2,h3⟩ := hj j
        exact ⟨h1,by omega,close_symm (close_add (close_symm h3) (close_symm hi))⟩

theorem witness (s : Pair m) (L : ℕ) (u : Pos m)
    (h : Linked s u) (hd : L < rank s u) :
    ∃ x ∈ trails u none L, Function.Injective x ∧ ∀ j : Fin L,
      differs s (x j) ∧ (x j).2 ≠ center m ∧ close L u (x j) := by
  obtain ⟨x,hx,he⟩ := extract s L u none trivial h hd
  refine ⟨x,hx,?_,?_⟩
  · intro i j hij
    have hi := (he i).2.1
    have hj := (he j).2.1
    rw [hij] at hi
    omega
  · intro j
    obtain ⟨hl,hr,hc⟩ := he j
    exact ⟨linked_diff hl,positive_bulk hl (by omega),hc⟩

end
end RenewalQEC.Distance.Surface.Square
