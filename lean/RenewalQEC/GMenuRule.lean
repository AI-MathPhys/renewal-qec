import RenewalQEC.GTwoBudget

/-! # G.3. Comparison with two-record pair rules on an arbitrary finite menu -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {m : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

theorem choose_rule (P : ι → Law 2 m 0.03) (a : ι → ℝ) :
    ∃ g : Row 2 m → Bool, ∀ i, ∃ h : ι → Row 2 m → Bool,
      (∀ j, follows (P i) (P j) (a i) (a j) (h j)) ∧
      risk (P i).tab (deterministicDecoder g)-bayesRisk (P i).tab ≤
        ∑ j, (risk (P i).tab (deterministicDecoder (h j))-bayesRisk (P i).tab) := by
  let s := fun y j => a j*((P j).best y/(P j).base^(2*m+1))
  have hs (y) : ∃ j, ∀ i, s y i ≤ s y j := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (s y) univ_nonempty
    exact ⟨j,fun i => hj _ (mem_univ _)⟩
  choose f hf using hs
  let g := fun y => (P (f y)).opt y
  refine ⟨g,fun i => ?_⟩
  let T := (P i).tab
  let h := fun j y => if s y i ≤ s y j then (P j).opt y else (P i).opt y
  refine ⟨h,?_,?_⟩
  · intro j y hy
    unfold h at hy
    split at hy
    · rename_i he; exact ⟨Ne.symm hy,he⟩
    · contradiction
  simp only [policy_loss,bayesRisk_bool,← sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun y _ => ?_
  let F := fun j => (if h j y then T y false else T y true)-min (T y false) (T y true)
  have hn (j) (_ : j ∈ univ) : 0 ≤ F j := by
    unfold F; split
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
  have he : g y = h (f y) y := (if_pos (hf y i) : h (f y) y = g y).symm
  rw [he]
  exact single_le_sum hn (mem_univ (f y))

theorem menu_bound (v : ι → ℝ) (hv : ∀ i, v i ∈ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∃ g : Cal m → Row 2 m → Bool,
      ∀ i, paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) (v i) ≤ C*((m:ℝ)+1) := by
  obtain ⟨e,he,he',h⟩ := model.compact_box (show IsCompact J from isCompact_Icc)
    interiorJ ⟨0.03,by norm_num [J]⟩
  have hc := Box.const_pos he he' model.hp
  let c := 128/Box.oracleConst e 0.03
  have hc' : 0 < c := by unfold c; positivity
  refine ⟨(Fintype.card ι:ℝ)*c*2,by positivity,?_⟩
  filter_upwards [distance_grows 2] with m hd
  let P := fun i => model.law hd (interiorJ (hv i))
  choose g hg using fun x : Cal m => choose_rule P (fun i => cal m (v i) x)
  refine ⟨g,fun i => ?_⟩
  choose f hf hh using fun x => hg x i
  have h1 (x : Cal m) : cal m (v i) x*excess 0.03 (deterministicDecoder (g x)) (v i) ≤
      ∑ j, cal m (v i) x*excess 0.03 (deterministicDecoder (f x j)) (v i) := by
    unfold excess
    rw [← mul_sum,← sum_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hh x)
      (model.pos (Set.Ioo_subset_Ico_self (interiorJ (hv i))) m).le) ((sampling m _ (hv i)).1 x)
  refine (sum_le_sum (s := univ) fun x _ => h1 x).trans ?_
  rw [sum_comm]
  have h2 (j : ι) : paid 0.03 (cal m) (fun x => deterministicDecoder (f x j)) (v i) ≤
      c*√((2:ℝ)*m+2) := by
    refine (budget_point (hv i) (hv j) hd (h hd _ (hv i)) (fun x => f x j) (fun x => hf x j)).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg hc'.le (sqrt_nonneg _)) (pow_le_one₀
      (exp_pos _).le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (sq_nonneg _))))
  refine (sum_le_sum (s := univ) fun j _ => h2 j).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_assoc _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩) (by positivity)

end
end RenewalQEC.Distance.TwoRecords
