import RenewalQEC.GBundleCost

/-! # G.5. Bounding the charge of the full geometric cover -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem trail_nn (p q : ℝ) (s : Support m) : 0 ≤ weightTrail p q s := by
  unfold weightTrail
  positivity

theorem flip_nn (r q : ℝ) : 0 ≤ weightFlip r q := by
  unfold weightFlip
  positivity

theorem charge_le (h : Params p v q r) (hr : r ≤ p) (D : Bundle m) :
    ∑ x : Bits D, charge p q r (assign D x) ≤
      (∏ c ∈ D.1.val, weightTrail p q c)*weightFlip r q^D.2.card := by
  have hv := terminal_interior h
  have hb : edgeCost (terminalRate p 0.03 r) ≤ 4*√p := by
    rw [edgeCost,← edge_charge ⟨hv.1.le,hv.2.le⟩]
    exact bulk_charge h hr
  have hm : edgeCost r ≤ 2*√r := mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_of_le_one_right h.late.1.le (sub_le_self _ h.late.1.le))) (by norm_num)
  have he (u : ℝ) : 0 ≤ edgeCost u := by unfold edgeCost; positivity
  rw [charge_total h,weight_product _ _ D.1.property]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (he _) hb _) (pow_le_pow_left₀ (he _) hm _)
      (pow_nonneg (he _) _) (by positivity)) (by positivity))
    (mul_nonneg (by positivity) (by rw [pow_mul]; positivity))) ?_
  rw [pow_add,mul_add,pow_add,weightFlip]
  simp only [div_pow,← pow_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact le_of_eq (by ac_rfl)

def catalogue (m : ℕ) := univ.filter (@admissible m)

theorem family_total (m : ℕ) (p q : ℝ) :
    (∑ C : {C : Family m // good C}, ∏ c ∈ C.val, weightTrail p q c) ≤
      exp (∑ c ∈ catalogue m, weightTrail p q c) := by
  let S := univ.filter (@good m)
  have he : (∑ C : {C : Family m // good C}, ∏ c ∈ C.val, weightTrail p q c) =
      ∑ C ∈ S, ∏ c ∈ C, weightTrail p q c :=
    (sum_subtype S (by simp [S]) (fun C => ∏ c ∈ C, weightTrail p q c)).symm
  rw [he]
  refine collections _ _ (trail_nn _ _) _ ?_
  intro C hC
  exact mem_powerset.mpr (fun c hc => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hC).2.1 c hc⟩)

theorem flip_total (m : ℕ) (r q : ℝ) :
    (∑ e : Finset (Axis m), weightFlip r q^e.card) ≤ exp ((side m:ℝ)*weightFlip r q) := by
  have he := collections (univ : Finset (Axis m)) (fun _ => weightFlip r q)
    (fun _ => flip_nn r q) univ (fun e _ => mem_powerset.mpr (subset_univ e))
  simpa only [prod_const,sum_const,card_univ,Fintype.card_fin,Axis,nsmul_eq_mul,side] using he

theorem all_charges (h : Params p v q r) (hr : r ≤ p) (m : ℕ) :
    ∑ i : Index m, charge p q r (assignments i) ≤
      exp ((∑ c ∈ catalogue m, weightTrail p q c)+(side m:ℝ)*weightFlip r q) := by
  rw [Fintype.sum_sigma,exp_add]
  refine le_trans (sum_le_sum (s := univ) (fun D _ => charge_le h hr D)) ?_
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul (family_total _ _ _) (flip_total _ _ _)
    (sum_nonneg fun e _ => pow_nonneg (flip_nn _ _) e.card) (exp_pos _).le

end
end RenewalQEC.Distance.Surface.Square.Column
