import RenewalQEC.RateBlocks

/-! # The two tilted products for either endpoint flip -/
namespace RenewalQEC.Distance.Law
noncomputable section
open Real Finset Interval

variable {K m : ℕ} {p : ℝ} (P Q : Law K m p)

def oddsRoot (t : Bool) (z : Boundary) :=
  √(edgePair P.a P.b P.c z) / √(edgePair P.a P.b P.c (toggle t z))

def tilted (t : Bool) (z : Boundary) :=
  edgePair P.a P.b P.c z * Q.oddsRoot t (toggle t z)

theorem twice (t : Bool) (z : Boundary) : toggle t (toggle t z) = z := by
  cases t <;> simp [toggle]

theorem root_pos (t : Bool) (z : Boundary) : 0 < P.oddsRoot t z :=
  div_pos (sqrt_pos.mpr (P.entry_pos _)) (sqrt_pos.mpr (P.entry_pos _))

theorem tilted_pos (t : Bool) (z : Boundary) : 0 < P.tilted Q t z :=
  mul_pos (P.entry_pos _) (Q.root_pos _ _)

theorem tilted_sum (t : Bool) : ∑ z, P.tilted Q t z = P.tiltSum Q := by
  cases t <;> simp [tilted,oddsRoot,Fintype.sum_prod_type,toggle,edgePair,tiltSum] <;> ring

theorem reverse_sum (t : Bool) : ∑ z, P.tilted Q t (toggle t z) = P.tiltSum Q := by
  let e : Boundary ≃ Boundary := (show Function.Involutive (toggle t) from twice t).toPerm
  exact (e.sum_comp (P.tilted Q t)).trans (P.tilted_sum Q t)

theorem tilted_overlap (t : Bool) :
    ∑ z, √(P.tilted Q t z * P.tilted Q t (toggle t z)) = P.aff := by
  have he (z : Boundary) :
      P.tilted Q t z * P.tilted Q t (toggle t z) =
        edgePair P.a P.b P.c z * edgePair P.a P.b P.c (toggle t z) := by
    have hu := Q.entry_pos z
    have hv := Q.entry_pos (toggle t z)
    simp only [tilted,oddsRoot,twice]
    field_simp
  simp only [he]
  cases t <;> simp [Fintype.sum_prod_type,toggle,edgePair,aff,
    sqrt_mul P.posA.le,sqrt_mul P.hb.le,sqrt_mul P.hc.le] <;> ring

theorem odds_word (t : Bool) (z : EdgeVec m) :
    wt (Q.oddsRoot t) z = √(Q.edgeWeight z) / √(Q.edgeWeight (toggle t ∘ z)) := by
  simp only [wt,oddsRoot,edgeWeight,Function.comp_apply,prod_div_distrib,
    sqrt_prod _ (fun _ _ => (Q.entry_pos _).le)]

theorem tilted_word (t : Bool) (z : EdgeVec m) :
    wt (P.tilted Q t) z = P.edgeWeight z *
      (√(Q.edgeWeight (toggle t ∘ z)) / √(Q.edgeWeight z)) := by
  simp only [wt,tilted,oddsRoot,twice,edgeWeight,Function.comp_apply,prod_mul_distrib,
    prod_div_distrib,sqrt_prod _ (fun _ _ => (Q.entry_pos _).le)]

theorem gap_err {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    gap a b c d = err (a*(√d/√c)) (b*(√c/√d)) := by
  have he : a*(√d/√c)*(b*(√c/√d)) = a*b := by field_simp
  have h1 : 0 ≤ a*(√d/√c) := by positivity
  have h2 : 0 ≤ b*(√c/√d) := by positivity
  rw [gap,err,sub_sq,sq_sqrt h1,sq_sqrt h2,
    mul_assoc (2:ℝ),← sqrt_mul h1,he]
  ring

theorem balanced_identity (t : Bool) :
    (∑ z, P.balancedGap Q z t) = errSum (2*m+1) (P.tilted Q t)
      (P.tilted Q t ∘ toggle t) (Q.oddsRoot t) := by
  refine sum_congr rfl fun z _ => ?_
  have hi : toggle t ∘ toggle t ∘ z = z := funext fun _ => twice t _
  have hrev : wt (P.tilted Q t ∘ toggle t) z = wt (P.tilted Q t) (toggle t ∘ z) := rfl
  rw [balancedGap,edgeGap,gap_err (P.edge_pos _) (P.edge_pos _) (Q.edge_pos _) (Q.edge_pos _),
    hrev,P.tilted_word Q,P.tilted_word Q,hi,Q.odds_word,kernel,balance,one_div,inv_div,mul_comm]

/-- The diagonal atoms have reciprocal design scores under the reverse
orientation. Their weights persist even as the singleton mass tends to zero. -/
theorem atom_concentration {r : ℝ} (t : Bool) (hr : 0 < r)
    (hx : r ≤ P.a * (√Q.b / √Q.a)) (hy : r ≤ P.c * (√Q.b / √Q.c))
    (hsep : 2*√Q.c ≤ √Q.a) :
    Concentrated (P.tilted Q t) (Q.oddsRoot t) r (P.tiltSum Q) ∧
    Concentrated (P.tilted Q t ∘ toggle t) (Q.oddsRoot t) r (P.tiltSum Q) := by
  let a : Boundary := (false,false)
  let b : Boundary := (true,true)
  have h : a ≠ b := by decide
  have ha : r ≤ P.tilted Q t a := by
    cases t <;> exact hx
  have hb : r ≤ P.tilted Q t b := by
    cases t <;> exact hy
  have hs : 2*Q.oddsRoot t b ≤ Q.oddsRoot t a := by
    have hu : 2*(√Q.c / √Q.b) ≤ √Q.a / √Q.b := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsep (sqrt_nonneg _)
    cases t <;> exact hu
  have hc : 2*Q.oddsRoot t (toggle t a) ≤ Q.oddsRoot t (toggle t b) := by
    have hu : 2*(√Q.b / √Q.a) ≤ √Q.b / √Q.c := by
      have hp := Q.posA
      have hp' := Q.hc
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsep (sqrt_nonneg Q.b)]
    cases t <;> exact hu
  constructor
  · intro u hu n
    have H := small_ball h (fun i => (P.tilted_pos Q t i).le) (Q.root_pos t) ha hb hr hs n hu
    rwa [P.tilted_sum Q] at H
  · intro u hu n
    have ht : toggle t b ≠ toggle t a := by
      intro he
      apply h
      simpa only [twice] using congrArg (toggle t) he.symm
    have H := small_ball (f := P.tilted Q t ∘ toggle t) ht
      (fun i => (P.tilted_pos Q t _).le) (Q.root_pos t)
      (by simpa only [Function.comp_apply,twice] using hb)
      (by simpa only [Function.comp_apply,twice] using ha) hr hc n hu
    simp only [Function.comp_apply,P.reverse_sum Q] at H
    exact H

theorem weighted_gap {r : ℝ} (hr : 0 < r)
    (hx : r ≤ P.a * (√Q.b / √Q.a)) (hy : r ≤ P.c * (√Q.b / √Q.c))
    (hsep : 2*√Q.c ≤ √Q.a) :
    r*√((m:ℝ)+1)*(∑ z, ∑ t, P.balancedGap Q z t) ≤
      64*P.tiltSum Q*((P.tiltSum Q)^(2*m+1)-P.aff^(2*m+1)) := by
  have h (t : Bool) := P.atom_concentration Q t hr hx hy hsep
  have ht (t : Bool) := two_blocks (fun i => (P.tilted_pos Q t i).le)
    (fun i => (P.tilted_pos Q t (toggle t i)).le) (Q.root_pos t)
    (P.tilted_sum Q t) (P.reverse_sum Q t) (P.tilted_overlap Q t) hr (h t).1 (h t).2 m
  rw [sum_comm,Fintype.sum_bool,P.balanced_identity Q,P.balanced_identity Q]
  simp only [Function.comp_def]
  linarith only [ht true,ht false]

end
end RenewalQEC.Distance.Law
