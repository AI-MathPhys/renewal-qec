import RenewalQEC.GAllRatios

/-! # C.2. Lemma S5 for every odd distance.
Use the stronger remainder-free result above the explicit distance cutoff.
For finitely many smaller distances, absorb a crude risk bound into exp(-d). -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter
variable {K : ℕ} {p : ℝ} {J : Set ℝ}

theorem Model.S5 (G : Model K p) (hc : IsCompact J) (hj : J ⊆ Set.Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ v ∈ J, ∀ w ∈ J,
      let d := (2:ℝ)*m+1
      let U := tiltRatio K p v w ^ (2*m+1)
      0 ≤ excess p (design K m p w) v ∧
      excess p (design K m p w) v ≤ C*U*(√d*|v-w|+d*(v-w)^2+exp (-d)) ∧
      U ≤ exp (C*d*(v-w)^2) := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨e,A,he,hA,ha⟩ := G.ratio_bounds hc hj hne
  obtain ⟨B,hB,hb⟩ := G.exact_stability hc hj
  obtain ⟨M,hM⟩ := eventually_atTop.1 (distance_grows K)
  let fee (m : ℕ) := (1/(p^(2*m+1)/2))/(e^(2*m+1)*exp (-((2:ℝ)*m+1)))
  let C := max A (max B (∑ i ∈ Finset.range M, fee i))
  have hp := G.hp
  have h1 : A ≤ C := le_max_left _ _
  have h2 : B ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC := hA.trans_le h1
  refine ⟨C,hC,?_⟩
  intro m v hv w hw
  let d := (2:ℝ)*m+1
  let U := tiltRatio K p v w ^ (2*m+1)
  let T := √d*|v-w|+d*(v-w)^2
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  obtain ⟨hu,hx⟩ := ha v hv w hw
  have he' : e^(2*m+1) ≤ U := pow_le_pow_left₀ he.le hu _
  have hU := (pow_pos he _).trans_le he'
  obtain ⟨hl,hm⟩ := G.bounds ⟨(hj hv).1.le,(hj hv).2⟩ (design K m p w)
  refine ⟨hl,?_,?_⟩
  · by_cases hn : M ≤ m
    · refine (hb (hM m hn) v hv w hw).2.1.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hU.le)
        (le_add_of_nonneg_right (exp_pos _).le) ht (mul_pos hC hU).le
    have hs : fee m ≤ C := by
      refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      exact Finset.single_le_sum (f := fee) (fun i _ => by unfold fee; positivity)
        (Finset.mem_range.mpr (lt_of_not_ge hn))
    have hh := (div_le_iff₀ (mul_pos (pow_pos he (2*m+1)) (exp_pos (-d)))).mp hs
    refine hm.trans (hh.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left he' hC.le)
      (le_add_of_nonneg_left ht) (exp_pos _).le (mul_pos hC hU).le
  · have hz := hx (2*m+1)
    push_cast at hz
    exact hz.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hd.le) (sq_nonneg _)))

end
end RenewalQEC.Distance.Interval
