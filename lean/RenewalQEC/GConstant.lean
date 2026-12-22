import RenewalQEC.GInterpolate

/-! # G.3. Sharp constant-order excess for every fixed budget of at least two

The grid grows like the square root of distance. The rule operates on
syndromes. Its performance is transferred between grid points only after
expanding the exact risk, so the decoder never observes a hidden history. -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {m : ℕ} {v e : ℝ}

theorem bill_sandwich (hv : v ∈ J) (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1))
    (h : Box e (model.law hd (interiorJ hv))) (g : Cal m → Row 2 m → Bool) :
    Box.oracleConst e 0.03 * fee g v ≤ √((2:ℝ)*m+2)*bill g v ∧
      √((2:ℝ)*m+2)*bill g v ≤ 42*fee g v := by
  have hf : 0 ≤ fee g v := add_nonneg zero_le_one
    (model.paid_bounds (interiorJ.trans Set.Ioo_subset_Ico_self)
      (sampling m) _ hv).1
  have he : (model.law hd (interiorJ hv)).base = base v :=
    max_eq_right (active hv).le
  have h1 := h.oracle_sharp
  rw [he] at h1
  rw [show (32+5*(↑(2:ℕ):ℝ))=42 by norm_num] at h1
  have hp := pow_pos (base_pos hv) (2*m+1)
  rw [bill_eq g hv,← mul_div_assoc,le_div_iff₀ hp,div_le_iff₀ hp]
  change _ ∧ _ ≤ (42:ℝ)*fee g v*base v^(2*m+1)
  have hl : Box.oracleConst e 0.03 * base v^(2*m+1) ≤
      √((2:ℝ)*m+2)*bayesRisk (table 2 m 0.03 v) := h1.1
  have hu : √((2:ℝ)*m+2)*bayesRisk (table 2 m 0.03 v) ≤ 42*base v^(2*m+1) := h1.2
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hl hf,mul_le_mul_of_nonneg_right hu hf]

theorem mesh_cap (g : Cal m → Row 2 m → Bool) (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1))
    (h : ∀ v, ∀ hv : v ∈ J, Box e (model.law hd (interiorJ hv)))
    {N : ℕ} (hN : 0 < N) (hl : widthD m ≤ (N:ℝ)^2) {C : ℝ}
    (hx : ∀ i, fee g (node N i) ≤ C) (hv : v ∈ J) :
    Box.oracleConst e 0.03*fee g v ≤ exp 6000*(84*C) := by
  obtain ⟨i,j,hi,hj,he⟩ := bracket hN hv
  have ht : widthD m*(node N j-node N i)^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sub_nonneg.mpr (hi.trans hj)) he 2) (width_pos _).le).trans ?_
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact hl
  have hh (k) := (bill_sandwich (node_mem hN k) hd (h _ (node_mem hN k)) g).2.trans
    (mul_le_mul_of_nonneg_left (hx k) (by norm_num : (0:ℝ) ≤ 42))
  have ho := bill_interp g hv (node_mem hN i) (node_mem hN j) hi hj ht
  refine (bill_sandwich hv hd (h v hv) g).1.trans
    ((mul_le_mul_of_nonneg_left ho (sqrt_nonneg _)).trans ?_)
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh i,hh j]) (exp_pos _).le

theorem uniform_two :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, recordCost 2 m 0.03 J 2 ≤ C := by
  have hn : J.Nonempty := ⟨_,OneRecord.leftJ⟩
  obtain ⟨e,he,he',h⟩ := model.compact_box (show IsCompact J from isCompact_Icc) interiorJ hn
  obtain ⟨A,hA,hg⟩ := sharp_menu
  have hc := Box.const_pos he he' model.hp
  have hr : 0 < 1-geometric := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  let B := 1+A*(2/(1-geometric))
  refine ⟨exp 6000*(84*B)/Box.oracleConst e 0.03,by unfold B; positivity,?_⟩
  filter_upwards [distance_grows 2,hg] with m hd hm
  obtain ⟨N,hN,h1,h2⟩ := mesh_size m
  obtain ⟨g,hu⟩ := hm N (node N) (node_mem hN)
  have hx (i) : fee g (node N i) ≤ B := add_le_add_right
    ((hu i).trans (mul_le_mul_of_nonneg_left (row_sum hN h2 i) hA.le)) _
  refine (model.cost_bounds (interiorJ.trans Set.Ioo_subset_Ico_self) hn (sampling m)
    (fun x => deterministicDecoder (g x))).2.trans
      (csSup_le (hn.image _) (Set.forall_mem_image.mpr ?_))
  intro v hv
  refine (le_add_of_nonneg_left zero_le_one).trans ?_
  rw [le_div_iff₀ hc,mul_comm]
  exact mesh_cap g hd (h hd) hN h1 hx hv

/-- The upper constant works simultaneously for all budgets at least two.
The lower constant can depend on the fixed budget. -/
theorem constant_order :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ m : ℕ in atTop, c ≤ recordCost 2 m 0.03 J k ∧ recordCost 2 m 0.03 J k ≤ C := by
  obtain ⟨C,hC,hu⟩ := uniform_two
  refine ⟨C,hC,fun k hk => ?_⟩
  obtain ⟨c,hc,hl⟩ := (fixed_budget k hk).1
  refine ⟨c,hc,?_⟩
  filter_upwards [hu,hl] with m h1 h2
  exact ⟨h2,(more_records (Set.Subset.refl J) ⟨_,OneRecord.leftJ⟩ hk m).trans h1⟩

end
end RenewalQEC.Distance.TwoRecords
