import RenewalQEC.GBulk

/-! # G.5. The probability bound in P6 from a family of cut witnesses -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {Ω I : Type} [Fintype Ω] [Fintype I] {n s L k : ℕ} {a C d : ℝ}

/-- The tilted marginal need only be dominated on the visited coordinates.
Each original history has independent bulk flags along the selected paths. -/
theorem path_score (ha : 0 < a) (hh : a < 1/2)
    (p : Ω → ℝ) (z : Ω → Fin n → Bool)
    (h : ∀ f : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ f x) →
      ∑ u, p u*f (z u) ≤ exp (2*C*d)*∑ x, iidMass (bern a) x*f x) :
    ∑ u, p u*score a (z u) ≤ exp (2*C*d)*(2*√(a*(1-a)))^n := by
  rw [← score_mean ha hh]
  exact h _ fun _ => prod_nonneg (fun _ _ => (boost_pos ha hh _).le)

/-- A cover by at most the stated number of disjoint-path choices.
The event may depend on both histories, including the adaptive cut. -/
theorem P6 (ha : 0 < a) (hh : a < 1/2)
    (p : Ω → ℝ) (hp : ∀ u, 0 ≤ p u) (E : Ω → Prop) [DecidablePred E]
    (z w : I → Ω → Fin (L*k) → Bool)
    (hE : ∀ u, E u → ∃ i, ∀ j, z i u j = true ∨ w i u j = true)
    (hc : (Fintype.card I:ℝ) ≤ 8^(4*s)*(100*(L:ℝ)^2*3^L)^k)
    (hz : ∀ i, ∀ f : (Fin (L*k) → Bool) → ℝ, (∀ x, 0 ≤ f x) →
      ∑ u, p u*f (z i u) ≤ exp (2*C*d)*∑ x, iidMass (bern a) x*f x)
    (hw : ∀ i, ∀ f : (Fin (L*k) → Bool) → ℝ, (∀ x, 0 ≤ f x) →
      ∑ u, p u*f (w i u) ≤ exp (2*C*d)*∑ x, iidMass (bern a) x*f x) :
    (∑ u, if E u then p u else 0) ≤
      2*exp (2*C*d)*8^(4*s)*(100*(L:ℝ)^2*(6*√(a*(1-a)))^L)^k := by
  let F i u := p u*score a (z i u)+p u*score a (w i u)
  have hn (i u) : 0 ≤ F i u := add_nonneg
    (mul_nonneg (hp _) (prod_nonneg fun _ _ => (boost_pos ha hh _).le))
    (mul_nonneg (hp _) (prod_nonneg fun _ _ => (boost_pos ha hh _).le))
  have h (u) : (if E u then p u else 0) ≤ ∑ i, F i u := by
    split
    · rename_i he
      obtain ⟨i,hi⟩ := hE u he
      refine le_trans ?_ (single_le_sum (fun j _ => hn j u) (mem_univ i))
      unfold F
      rw [← mul_add]
      exact le_mul_of_one_le_right (hp u) (either_nonzero ha hh hi)
    · exact sum_nonneg fun i _ => hn i u
  have h1 (i) : ∑ u, F i u ≤ 2*(exp (2*C*d)*(2*√(a*(1-a)))^(L*k)) := by
    unfold F
    rw [sum_add_distrib,two_mul]
    exact add_le_add (path_score ha hh _ _ (hz i)) (path_score ha hh _ _ (hw i))
  refine (sum_le_sum (s := univ) fun u _ => h u).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun i _ => h1 i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ 2*(exp (2*C*d)*(2*√(a*(1-a)))^(L*k)))).trans_eq ?_
  rw [show 6*√(a*(1-a)) = 3*(2*√(a*(1-a))) by ring,pow_mul,mul_pow 3,
    mul_pow _ (_ * _) k,mul_pow _ _ k]
  ring

theorem expected_disagreements (p D : Ω → ℝ) (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u = 1)
    (E : Ω → Prop) [DecidablePred E] (hc : 0 ≤ C*d) (hd : ∀ u, D u ≤ d^2)
    (hu : ∀ u, ¬ E u → D u ≤ C*d) (he : (∑ u, if E u then p u else 0) ≤ exp (-d)) :
    ∑ u, p u*D u ≤ C*d+d^2*exp (-d) := by
  have h (u) : p u*D u ≤ p u*(C*d)+d^2*(if E u then p u else 0) := by
    split
    · exact (mul_le_mul_of_nonneg_left (hd u) (hp _)).trans
        (by rw [mul_comm (d^2)]; exact le_add_of_nonneg_left (mul_nonneg (hp _) hc))
    · rename_i h
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (hu u h) (hp _)
  refine (sum_le_sum (s := univ) fun u _ => h u).trans ?_
  rw [sum_add_distrib,← sum_mul,hn,one_mul,← mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) _

end
end RenewalQEC.Distance.Surface
