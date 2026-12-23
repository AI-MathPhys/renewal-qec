import RenewalQEC.GNarrowInterp

/-! # G.2. Comparison with the oracle throughout a mesh cell -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

variable {m : ℕ}

theorem bill_sandwich (hv : v ∈ J) (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1))
    (h : Box e (model.law hd (interiorJ hv))) (g : Row 2 m → Bool) :
    Box.oracleConst e 0.03 * fee g v ≤ √((2:ℝ)*m+2)*bill g v ∧
      √((2:ℝ)*m+2)*bill g v ≤ 42*fee g v := by
  have hf : 0 ≤ fee g v := add_nonneg zero_le_one
    (model.bounds (Set.Ioo_subset_Ico_self (interiorJ hv)) (deterministicDecoder g)).1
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

theorem mesh_cap (g : Row 2 m → Bool) (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1))
    (h : ∀ v, ∀ hv : v ∈ J, Box e (model.law hd (interiorJ hv)))
    {N : ℕ} (hN : 0 < N) (hl : widthD m ≤ (N:ℝ)^2) {C : ℝ}
    (hx : ∀ i, fee g (node N i) ≤ C) (hv : v ∈ J) :
    Box.oracleConst e 0.03*fee g v ≤ exp 10000000*(84*C) := by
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

end
end RenewalQEC.Distance.Narrow
