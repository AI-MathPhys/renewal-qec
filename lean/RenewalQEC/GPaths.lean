import RenewalQEC.GSigns
import RenewalQEC.GBlock

/-! # G.5. Estimates after sparse-cut and exterior-path enumeration

These are conditional on the counting and representation steps. No lattice
connectivity or posterior-coupling assumption is built into a definition. -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset Filter Topology

theorem choose_box {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᶠ L : ℕ in atTop, 100*(L:ℝ)^2*r^L < (exp (-1)/8^4)^64 := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr').const_mul 100
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const
    (by positivity : (0:ℝ) < (exp (-1)/8^4)^64)] with L h
  exact (le_of_eq (by ring : 100*(L:ℝ)^2*r^L = 100*((L:ℝ)^2*r^L))).trans_lt h

theorem P6_tail {s k : ℕ} {C d a : ℝ} (hd : 1 ≤ d) (hs : (2*C+2)*d ≤ s)
    (hk : s ≤ 64*k) (ha : 0 ≤ a) (hu : a ≤ (exp (-1)/8^4)^64) :
    2*exp (2*C*d)*8^(4*s)*a^k ≤ exp (-d) := by
  have h0 : 0 ≤ exp (-1)/8^4 := by positivity
  have h1 : exp (-1)/8^4 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith [exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)]
  have h2 : a^k ≤ (exp (-1)/8^4)^s := (pow_le_pow_left₀ ha hu k).trans (by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 hk)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity :
    0 ≤ 2*exp (2*C*d)*8^(4*s))).trans ?_
  rw [div_pow,pow_mul,mul_assoc,mul_div_cancel₀ _ (by positivity : ((8:ℝ)^4)^s ≠ 0)]
  rw [← exp_nat_mul,mul_assoc,← exp_add]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem P10 {H J W h c : ℝ} {k m j n l : ℕ}
    (hw : 0 ≤ W) (hh : 0 < h) (hh' : h ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hn : n ≤ k) (hl : l ≤ 2*m+j) (hJ : J ≤ W)
    (hH : W*h^n*c^l ≤ H) : J ≤ H/(h^k*c^(2*m+j)) := by
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ h^k*c^(2*m+j))).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le hh' hn) hw)
    (pow_le_pow_of_le_one hc.le hc' hl) (by positivity) (by positivity)).trans hH

theorem collections {X : Type} (s : Finset X) (w : X → ℝ) (hw : ∀ i, 0 ≤ w i)
    (allowed : Finset (Finset X)) (ha : allowed ⊆ s.powerset) :
    (∑ t ∈ allowed, ∏ i ∈ t, w i) ≤ exp (∑ i ∈ s, w i) := by
  refine (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => prod_nonneg fun i _ => hw i)).trans ?_
  rw [← prod_one_add,exp_sum]
  exact prod_le_prod (fun i _ => by have := hw i; positivity)
    (fun i _ => by linarith [add_one_le_exp (w i)])

theorem long_paths {u c d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (hx : pathRatio u < 1)
    (n : ℕ) (count : ℕ → ℝ) (hc : ∀ i ∈ range n, count i ≤ 16*d*3^(i+1)) :
    (∑ i ∈ range n, count i*16*(4*u/0.15)^(i+2)/c^2) ≤
      d*256*(pathRatio u)^2/(1-pathRatio u)/c^2 := by
  have h0 : 0 ≤ pathRatio u := by unfold pathRatio; positivity
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ range n, d*256*(pathRatio u)^2*(pathRatio u)^i := by
      refine sum_le_sum fun i hi => ?_
      have hh := (hc i hi).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : i+1 ≤ i+2)) (by positivity))
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
        (by norm_num : (0:ℝ) ≤ 16)) (by positivity : 0 ≤ (4*u/0.15)^(i+2))).trans_eq ?_
      rw [show 16*d*3^(i+2)*16*(4*u/0.15)^(i+2) =
        d*256*(3*(4*u/0.15))^(i+2) by rw [mul_pow]; ring,
        show 3*(4*u/0.15) = pathRatio u by unfold pathRatio; ring,pow_add]
      ring
    _ ≤ _ := by
      rw [← mul_sum,le_div_iff₀ (sub_pos.mpr hx),mul_assoc,geom_sum_mul_neg]
      exact mul_le_of_le_one_right (by positivity) (by linarith [pow_nonneg h0 n])

theorem P11 {u v q d H H₀ : ℝ} (hu : 0 ≤ u) (hd : 1 ≤ d)
    (hq : 0 < bridge q) (hx : pathRatio u < 1) (h0 : 0 < H₀) (hl : H₀ ≤ H)
    (n : ℕ) (count : ℕ → ℝ) (hc : ∀ i ∈ range n, count i ≤ 16*d*3^(i+1))
    (h : H ≤ H₀*exp ((d-1)*(15*u/bridge q) + 4*16*(4*u/0.15)/bridge q^2 +
      d*(2*v/0.15)/bridge q^2 +
      ∑ i ∈ range n, count i*16*(4*u/0.15)^(i+2)/bridge q^2)) :
    1 ≤ H/H₀ ∧ H/H₀ ≤ exp (256*u/(0.15*bridge q^2)+d*kappa u v q) := by
  refine ⟨(one_le_div h0).mpr hl,?_⟩
  rw [div_le_iff₀ h0,mul_comm _ H₀]
  refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) h0.le)
  have ht := long_paths (c := bridge q) hu (by linarith : 0 ≤ d) hx n count hc
  unfold kappa
  rw [← div_div]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht,show 0 ≤ 15*u*(bridge q)⁻¹ by positivity]

end
end RenewalQEC.Distance.Surface
