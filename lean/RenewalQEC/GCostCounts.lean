import RenewalQEC.GCostSlice

/-! # G.5. Counting covered sites and intervening cuts, including overlapping intervals -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


def hit (u : ℕ → Bool) (a n : ℕ) := ∑ i ∈ range n, (u (a+i)).toNat
def cut (x : ℕ → Symbol) (u : ℕ → Bool) (i : ℕ) :=
  if u i ≠ u (i+1) ∨ (u i = false ∧ (x (i+1)).2 ≠ flat 2 false) then 1 else (0:ℕ)
def cuts (x : ℕ → Symbol) (u : ℕ → Bool) (a n : ℕ) := ∑ i ∈ range n, cut x u (a+i)

theorem hit_add (u : ℕ → Bool) (a n k : ℕ) :
    hit u a (n+k) = hit u a n+hit u (a+n) k := by
  simp only [hit,sum_range_add,add_assoc]

theorem cuts_add (x : ℕ → Symbol) (u : ℕ → Bool) (a n k : ℕ)
    (h : cut x u (a+n) = 1) :
    cuts x u a (n+1+k) = cuts x u a n+cuts x u (a+(n+1)) k+1 := by
  unfold cuts
  rw [sum_range_add,sum_range_succ,h]
  simp only [add_assoc]
  omega

theorem constant_piece (x : ℕ → Symbol) (u : ℕ → Bool) (a n : ℕ)
    (h : ∀ i < n, cut x u (a+i) ≠ 1) :
    (∀ i ≤ n, u (a+i) = u a) ∧
    (u a = false → ∀ i < n, (x (a+i+1)).2 = flat 2 false) := by
  have h1 (i : ℕ) (hi : i < n) :
      u (a+i) = u (a+i+1) ∧ (u (a+i) = false → (x (a+i+1)).2 = flat 2 false) := by
    simpa [cut] using h i hi
  have he (i : ℕ) (hi : i ≤ n) : u (a+i) = u a := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc,← (h1 j (by omega)).1,ih (by omega)]
  exact ⟨he,fun ha i hi => (h1 i hi).2 ((he i hi.le).trans ha)⟩

theorem cost_whole (hv : Valid v q 0) (hw : Valid w q 0) (ha : v ≤ 0.75) (hb : w ≤ 0.75)
    (x : ℕ → Symbol) (u : ℕ → Bool) (hx : ∀ i, u i = false → (x i).1 = false)
    (a n : ℕ) (h : ∀ i < n, cut x u (a+i) ≠ 1) :
    cost v w q 0 (slice x a (n+1))*0.15^hit u a (n+1)*bridge q^cuts x u a n ≤
      cost v w q 0 (0 : Word (n+1)) := by
  obtain ⟨he,hh⟩ := constant_piece x u a n h
  have hc : cuts x u a n = 0 := by
    refine sum_eq_zero fun i hi => ?_
    specialize h i (mem_range.mp hi)
    unfold cut at *
    split
    · rename_i h'
      exact (h (if_pos h')).elim
    rfl
  have hn : hit u a (n+1) = ∑ _i ∈ range (n+1), (u a).toNat :=
    sum_congr rfl fun i hi => congrArg Bool.toNat (he i (by have := mem_range.mp hi; omega))
  rw [hc,pow_zero,mul_one,hn]
  cases hu : u a with
  | false =>
    have h1 (i : Fin (n+1)) : (slice x a (n+1) i).1 = false :=
      hx _ ((he i.val (by omega)).trans hu)
    have h2 (i : Fin n) : (slice x a (n+1) i.succ).2 = flat 2 false := by
      simpa only [slice,Fin.val_succ,add_assoc] using hh hu i.val i.isLt
    rw [clean_cost v w q 0 _ h1 h2]
    simp
  | true =>
    simp only [Bool.toNat_true,sum_const,card_range,smul_eq_mul,mul_one]
    exact (mul_le_of_le_one_left (by positivity) (cost_one hv hw _)).trans
      (cost_floor hv hw ha hb n)

end
end RenewalQEC.Distance.Surface.Line
