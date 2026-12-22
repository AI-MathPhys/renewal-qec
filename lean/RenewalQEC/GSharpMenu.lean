import RenewalQEC.GSharpPoint

/-! # G.3. Menu bounds without a polynomial prefactor -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {m : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

theorem sharp_menu :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, ∀ v : Fin (N+1) → ℝ,
      (∀ i, v i ∈ J) → ∃ g : Cal m → Row 2 m → Bool,
      ∀ i, paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) (v i) ≤
        C*∑ j, decay (v i) (v j)^(2*m+1) := by
  obtain ⟨K,hK,hU⟩ := uniform_half
  obtain ⟨e,he,he',h⟩ := model.compact_box (show IsCompact J from isCompact_Icc)
    interiorJ ⟨0.03,by norm_num [J]⟩
  have hc := Box.const_pos he he' model.hp
  refine ⟨128*K/Box.oracleConst e 0.03,by positivity,?_⟩
  filter_upwards [distance_grows 2] with m hd
  intro N v hv
  let P := fun i : Fin (N+1) => model.law hd (interiorJ (hv i))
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
  rw [mul_sum]
  exact sum_le_sum fun j _ => sharp_point hK hU (hv i) (hv j) hd
    (h hd _ (hv i)) (fun x => f x j) (fun x => hf x j)

end
end RenewalQEC.Distance.TwoRecords
