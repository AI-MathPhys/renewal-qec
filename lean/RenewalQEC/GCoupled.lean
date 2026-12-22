import RenewalQEC.GReadout

/-! # G.5. From posterior disagreement to a readout derivative bound -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {q t : ℝ} (τ : I → Equiv.Perm Y)

def bitRatio (q : ℝ) (a : Bool) := bitProb (!a) q / bitProb a q

def posterior (p : X → Y → ℝ) (b : X → Y → I → Bool) (q : ℝ) (y : Y) (x : X) :=
  p x y*(∏ i, bitProb (b x y i) q)/readout p b q y

omit [Fintype Y] in
theorem posterior_ratio (p : X → Y → ℝ) (b : X → Y → I → Bool)
    (hp : ∀ i x y, p x (τ i y) = p x y)
    (hb : ∀ i x y, b x (τ i y) i = !(b x y i))
    (he : ∀ i x y j, j ≠ i → b x (τ i y) j = b x y j)
    (hq : 0 < q) (hr : 0 < 1-2*q) (y : Y) (i : I) :
    readout p b q (τ i y)/readout p b q y =
      ∑ x, posterior p b q y x * bitRatio q (b x y i) := by
  classical
  conv_lhs => lhs; unfold readout
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  have hh : (∏ j ∈ univ.erase i, bitProb (b x (τ i y) j) q) =
      ∏ j ∈ univ.erase i, bitProb (b x y j) q :=
    prod_congr rfl fun j hj => by rw [he i x y j (mem_erase.mp hj).1]
  have hu : 0 < bitProb (b x y i) q := by unfold bitProb; split <;> linarith
  unfold posterior bitRatio
  rw [hp,← mul_prod_erase _ (fun j => bitProb (b x (τ i y) j) q) (mem_univ i),
    ← mul_prod_erase _ (fun j => bitProb (b x y j) q) (mem_univ i),hh,hb,div_mul_eq_mul_div]
  congr 1
  field_simp

def changes (a b : I → Bool) : ℝ := ∑ i, if a i = b i then (0:ℝ) else 1

theorem bit_difference (hq : 0 < q) (hr : 0 < 1-2*q) (a b : Bool) :
    |bitRatio q a-bitRatio q b| =
      (if a = b then 0 else 1)*((1-2*q)/(q*(1-q))) := by
  have h1 : 0 < 1-q := by linarith
  have h : (1-q)/q-q/(1-q) = (1-2*q)/(q*(1-q)) := by field_simp; ring
  cases a <;> cases b <;> simp [bitRatio,bitProb]
  · rw [abs_sub_comm,h,abs_of_pos (by positivity)]
  · rw [h,abs_of_pos (by positivity)]

omit [Fintype Y] in
theorem local_control {P Q : Y → ℝ} (hp : ∀ y, 0 < P y) (hr : ∀ y, 0 < Q y)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hq : 0 < q) (hu : 0 < 1-2*q)
    (y : Y) (μ D : X → ℝ) (hm : ∀ x, 0 ≤ μ x) (a b : X → I → Bool)
    (hP : ∀ i, P (τ i y)/P y = ∑ x, μ x*bitRatio q (a x i))
    (hQ : ∀ i, Q (τ i y)/Q y = ∑ x, μ x*bitRatio q (b x i))
    (hd : ∀ x, changes (a x) (b x) ≤ 4*D x) :
    0 ≤ localGap τ P Q t y ∧
      localGap τ P Q t y ≤ (∑ x, μ x * D x)*4*((1-2*q)/(q*(1-q))) := by
  have hg (i : I) := gap_bounds ht (div_nonneg (hp (τ i y)).le (hp y).le)
    (div_nonneg (hr (τ i y)).le (hr y).le)
  refine ⟨sum_nonneg (fun i _ => (hg i).1),?_⟩
  let c := (1-2*q)/(q*(1-q))
  have hc : 0 < c := div_pos hu (mul_pos hq (by linarith))
  calc
    _ ≤ ∑ i, ∑ x, μ x*((if a x i = b x i then (0:ℝ) else 1)*c) := by
      refine sum_le_sum fun i _ => (hg i).2.trans ?_
      rw [hP,hQ,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
      rw [← mul_sub,abs_mul,abs_of_nonneg (hm x),bit_difference hq hu]
    _ ≤ _ := by
      rw [sum_comm,sum_mul,sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum,← sum_mul,← mul_assoc,mul_assoc (μ x) (D x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hd x).trans_eq (mul_comm _ _)) (hm x)) hc.le

theorem derivative_bound [Nonempty Y] (P Q : ℝ → Y → ℝ)
    (hp : ∀ y, 0 < P q y) (hr : ∀ y, 0 < Q q y)
    (hP : ∀ y, HasDerivAt (fun r => P r y) (slope τ (P q) q y) q)
    (hQ : ∀ y, HasDerivAt (fun r => Q r y) (slope τ (Q q) q y) q)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hq : 0 < q) (hu : 0 < 1-2*q)
    (μ D : Y → X → ℝ) (hm : ∀ y x, 0 ≤ μ y x) (a b : Y → X → I → Bool)
    (ha : ∀ y i, P q (τ i y)/P q y = ∑ x, μ y x*bitRatio q (a y x i))
    (hb : ∀ y i, Q q (τ i y)/Q q y = ∑ x, μ y x*bitRatio q (b y x i))
    (hd : ∀ y x, changes (a y x) (b y x) ≤ 4*D y x) {d : ℝ} (hd' : 0 < d) :
    |deriv (fun r => log (moment (P r) (Q r) t)) q|/d ≤
      4*((∑ y, weight t (P q y) (Q q y)*(∑ x, μ y x*D y x))/moment (P q) (Q q) t)/
        (d*q*(1-q)) := by
  have h (y : Y) := local_control τ hp hr ht hq hu y (μ y) (D y) (hm y)
    (a y) (b y) (ha y) (hb y) (hd y)
  have hw (y : Y) : 0 < weight t (P q y) (Q q y) :=
    mul_pos (rpow_pos_of_pos (hp y) _) (rpow_pos_of_pos (hr y) _)
  have hn : 0 < moment (P q) (Q q) t := sum_pos (fun y _ => hw y) univ_nonempty
  have hz : 0 ≤ ∑ y, weight t (P q y) (Q q y)*localGap τ (P q) (Q q) t y :=
    sum_nonneg fun y _ => mul_nonneg (hw y).le (h y).1
  have hl := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (h y).2 (hw y).le
  simp only [← mul_assoc,← sum_mul] at hl
  rw [(log_slope τ P Q t hp hr hP hQ).deriv,abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hl hn.le) hu.le) hd'.le).trans_eq ?_
  have h1 : 0 < 1-q := by linarith
  field_simp

end
end RenewalQEC.Distance.Surface
