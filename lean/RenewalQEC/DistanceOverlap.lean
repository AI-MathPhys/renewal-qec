import RenewalQEC.DistanceTilt

/-! # F.3. The error exponent of product overlap under an involution

A finite exponential tilt avoids a probabilistic limit theorem. On the
zero-mass part of the tilted law, likelihood ratios are set to one.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {X : Type*} [Fintype X]

def siteAffinity (P Q : X → ℝ) := ∑ x, Real.sqrt (P x * Q x)
def overlap (P Q : X → ℝ) (n : ℕ) :=
  ∑ x : Fin n → X, min (iidMass P x) (iidMass Q x)

theorem overlap_upper {P Q : X → ℝ} (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x) (n : ℕ) :
    overlap P Q n ≤ siteAffinity P Q ^ n := by
  let f := fun (_ : Fin n) (x : X) => Real.sqrt (P x*Q x)
  calc
    _ ≤ ∑ x : Fin n → X, Real.sqrt (iidMass P x * iidMass Q x) :=
      Finset.sum_le_sum fun x _ => min_le_root (Finset.prod_nonneg fun i _ => hp (x i))
        (Finset.prod_nonneg fun i _ => hq (x i))
    _ = ∑ x : Fin n → X, ∏ i, f i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [iidMass, iidMass, ← Finset.prod_mul_distrib,
        Real.sqrt_prod _ (fun i _ => mul_nonneg (hp (x i)) (hq (x i)))]
    _ = _ := by rw [← Fintype.prod_sum f]; simp [f, siteAffinity]

def tilt (P Q : X → ℝ) (x : X) := Real.sqrt (P x*Q x) / siteAffinity P Q

def testRatio (a : ℝ) (ν P : X → ℝ) (x : X) :=
  if ν x = 0 then 1 else a * ν x / P x

theorem tilt_norm {P Q : X → ℝ} (h : 0 < siteAffinity P Q) :
    ∑ x, tilt P Q x = 1 := by
  unfold tilt
  rw [← Finset.sum_div]
  exact div_self h.ne'

theorem tilt_swap (P Q : X → ℝ) : tilt Q P = tilt P Q := by
  funext x
  simp [tilt, siteAffinity, mul_comm]

theorem tilt_test {P Q : X → ℝ} (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (e : X ≃ X) (ep : ∀ x, P (e x) = Q x) (eq : ∀ x, Q (e x) = P x)
    {a : ℝ} (ha : 0 < a) (hh : a < siteAffinity P Q) :
    (∀ x, 0 < testRatio a (tilt P Q) P x) ∧
      ∑ x, tilt P Q x * Real.log (testRatio a (tilt P Q) P x) < 0 := by
  let ν := tilt P Q
  let H := siteAffinity P Q
  let f := fun x => ν x * Real.log (testRatio a ν P x)
  have hH : 0 < H := ha.trans hh
  have hv (x) (hx : ν x ≠ 0) : 0 < P x ∧ 0 < Q x := by
    constructor
    · exact (hp x).lt_of_ne fun he => hx (by simp [ν, tilt, ← he])
    · exact (hq x).lt_of_ne fun he => hx (by simp [ν, tilt, ← he])
  constructor
  · intro x
    unfold testRatio
    split
    · norm_num
    · rename_i hx
      have hp' := (hv x hx).1
      have hu : 0 < tilt P Q x := lt_of_le_of_ne
        (div_nonneg (Real.sqrt_nonneg _) hH.le) (Ne.symm hx)
      positivity
  have hs (x) : f x + f (e x) = ν x * (2*Real.log (a/H)) := by
    have he : ν (e x) = ν x := by simp [ν, tilt, ep, eq, mul_comm]
    unfold f testRatio
    rw [he, ep]
    by_cases hx : ν x = 0
    · simp [hx]
    obtain ⟨h1,h2⟩ := hv x hx
    rw [if_neg hx, if_neg hx]
    change (Real.sqrt (P x * Q x)/H) * Real.log (a * (Real.sqrt (P x * Q x)/H) / P x) +
      (Real.sqrt (P x * Q x)/H) * Real.log (a * (Real.sqrt (P x * Q x)/H) / Q x) = _
    rw [Real.log_div (by positivity) h1.ne', Real.log_div (by positivity) h2.ne',
      Real.log_mul ha.ne' (by positivity), Real.log_div (by positivity) hH.ne',
      Real.log_sqrt (by positivity), Real.log_mul h1.ne' h2.ne', Real.log_div ha.ne' hH.ne']
    change _ = (Real.sqrt (P x * Q x)/H) * _
    ring
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hs x)
  rw [Finset.sum_add_distrib, e.sum_comp f, ← Finset.sum_mul, show ∑ x, ν x = 1 from tilt_norm hH] at ht
  change ∑ x, f x < 0
  linarith [Real.log_neg (by positivity : 0 < a/H) ((div_lt_one hH).mpr hh)]

omit [Fintype X] in
theorem test_lower {ν P : X → ℝ} (hp : ∀ x, 0 ≤ P x)
    (hs : ∀ x, ν x ≠ 0 → 0 < P x) {a : ℝ} {n : ℕ} (x : Fin n → X)
    (h : iidMass (testRatio a ν P) x < 1) : a^n * iidMass ν x ≤ iidMass P x := by
  have h0 : 0 ≤ iidMass P x := Finset.prod_nonneg fun i _ => hp (x i)
  by_cases ht : iidMass ν x = 0
  · simpa [ht] using h0
  have hn (i : Fin n) : ν (x i) ≠ 0 :=
    fun hi => ht (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  apply le_trans _ (mul_le_of_le_one_left h0 h.le)
  unfold iidMass
  rw [← Finset.prod_mul_distrib]
  simp_rw [show ∀ i, testRatio a ν P (x i) * P (x i) = a * ν (x i) from fun i => by
    rw [testRatio, if_neg (hn i), div_mul_cancel₀ _ (hs (x i) (hn i)).ne']]
  simp [Finset.prod_mul_distrib]

/-- Both likelihood tests under the same tilted product law.
The exceptional mass falls geometrically. -/
theorem overlap_lower {P Q : X → ℝ} (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (e : X ≃ X) (ep : ∀ x, P (e x) = Q x) (eq : ∀ x, Q (e x) = P x)
    {a : ℝ} (ha : 0 < a) (hh : a < siteAffinity P Q) :
    ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ n, a^n*(1-2*m^n) ≤ overlap P Q n := by
  let ν := tilt P Q
  have hH := ha.trans hh
  have hn : ∑ x, ν x = 1 := tilt_norm hH
  have hv (x) : 0 ≤ ν x := div_nonneg (Real.sqrt_nonneg _) hH.le
  have h1 := tilt_test hp hq e ep eq ha hh
  have h2 := tilt_test hq hp e eq ep ha (by simpa [siteAffinity,mul_comm] using hh)
  rw [tilt_swap P Q] at h2
  let R := fun x (i : Bool) => if i then testRatio a ν P x else testRatio a ν Q x
  have hr (x i) : 0 ≤ R x i := by
    cases i; exact (h2.1 x).le; exact (h1.1 x).le
  have hf (i) : favorable ν (fun x => R x i) := by
    cases i; exact Or.inr h2; exact Or.inr h1
  obtain ⟨t,m,ht,_,hm,hm',h⟩ := common_tilt hv hn hr hf
  refine ⟨m,hm,hm',fun n => ?_⟩
  let cost := fun (i : Bool) (x : Fin n → X) =>
    iidMass ν x * (iidMass (fun z => R z i) x)^t
  have hc (i : Bool) : ∑ x, cost i x ≤ m^n := iid_moment hv hr h (fun _ => i)
  have hsum : 1-2*m^n ≤ ∑ x : Fin n → X, (iidMass ν x - (cost true x + cost false x)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, iid_one hn]
    linarith [hc true,hc false]
  apply le_trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg ha.le _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h0 : 0 ≤ iidMass ν x := Finset.prod_nonneg fun i _ => hv (x i)
  have hpos (i) : 0 ≤ cost i x := mul_nonneg h0
    (Real.rpow_nonneg (Finset.prod_nonneg fun j _ => hr (x j) i) _)
  have hbad (i) (hi : ¬ iidMass (fun z => R z i) x < 1) : iidMass ν x ≤ cost i x :=
    le_mul_of_one_le_right h0 (Real.one_le_rpow (le_of_not_gt hi) ht.le)
  have hlo : 0 ≤ min (iidMass P x) (iidMass Q x) :=
    le_min (Finset.prod_nonneg fun i _ => hp (x i)) (Finset.prod_nonneg fun i _ => hq (x i))
  by_cases hP : iidMass (fun z => R z true) x < 1
  · by_cases hQ : iidMass (fun z => R z false) x < 1
    · apply le_trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (add_nonneg (hpos true) (hpos false))) (pow_nonneg ha.le n))
      apply le_min
      · exact test_lower hp (fun z hz => (hp z).lt_of_ne fun he => hz
          (by simp [ν, tilt, ← he])) x hP
      · exact test_lower hq (fun z hz => (hq z).lt_of_ne fun he => hz
          (by simp [ν, tilt, ← he])) x hQ
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha.le n)
        (sub_nonpos.mpr ((hbad false hQ).trans (le_add_of_nonneg_left (hpos true))))) hlo
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha.le n)
      (sub_nonpos.mpr ((hbad true hP).trans (le_add_of_nonneg_right (hpos false))))) hlo

/-- Root asymptotics with constant prefactors. This lemma also transfers
the overlap estimates to a risk bounded by finitely many such terms. -/
theorem sandwich_root {D : ℕ → ℝ} {H C : ℝ} (hh : 0 < H)
    (upper : ∀ᶠ n in atTop, D n ≤ C*H^n)
    (lower : ∀ a : ℝ, 0 < a → a < H → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c*a^n ≤ D n) :
    Tendsto (fun n => (D n)^((n:ℝ)⁻¹)) atTop (𝓝 H) := by
  obtain ⟨c,hc,hlo⟩ := lower _ (half_pos hh) (half_lt_self hh)
  have hn : ∀ᶠ n in atTop, 0 ≤ D n :=
    hlo.mono fun n h => le_trans (by positivity) h
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hh hb)
    obtain ⟨ha0,_⟩ := max_lt_iff.mp ha
    obtain ⟨k,hk,hl⟩ := lower a ha0 ha'
    have hv := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (le_max_left 0 b) ha0.le) ((div_lt_one ha0).mpr ha)
    filter_upwards [hl,hv.eventually_lt_const hk,hn,eventually_gt_atTop 0] with n h1 h2 h3 h4
    rw [div_pow, div_lt_iff₀ (pow_pos ha0 n)] at h2
    have hr := Real.rpow_lt_rpow (pow_nonneg (le_max_left 0 b) n)
      (h2.trans_le h1) (by positivity : 0 < (n:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (le_max_left 0 b) h4.ne'] at hr
    exact (le_max_right _ _).trans_lt hr
  · intro b hb
    have hb0 := hh.trans hb
    have hv := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hh.le hb0.le) ((div_lt_one hb0).mpr hb)).const_mul C
    rw [mul_zero] at hv
    filter_upwards [upper,hv.eventually_lt_const zero_lt_one,hn,eventually_gt_atTop 0] with n h1 h2 h3 h4
    rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hb0 n)] at h2
    have hr := Real.rpow_lt_rpow h3 (h1.trans_lt h2) (by positivity : 0 < (n:ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast hb0.le h4.ne'] at hr

theorem overlap_root {P Q : X → ℝ} (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (e : X ≃ X) (ep : ∀ x, P (e x) = Q x) (eq : ∀ x, Q (e x) = P x)
    (hh : 0 < siteAffinity P Q) :
    Tendsto (fun n => (overlap P Q n)^((n:ℝ)⁻¹)) atTop (𝓝 (siteAffinity P Q)) := by
  apply sandwich_root (C := 1) hh (Eventually.of_forall fun n => by simpa using overlap_upper hp hq n)
  intro a ha ha'
  obtain ⟨m,hm,hm',hl⟩ := overlap_lower hp hq e ep eq ha ha'
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hm hm').eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)] with n h
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ha.le n)) (hl n)

/-- Ideal oracle exponent for the finite shift sandwich of F.3. The
maximizing shift suffices for the lower bound. Neither tail convergence
nor positivity of the other affinities is assumed. -/
theorem oracle_root {I : Type*} [Fintype I] {P : X → ℝ} {Q : I → X → ℝ}
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ i x, 0 ≤ Q i x) (k : I)
    (e : X ≃ X) (ep : ∀ x, P (e x) = Q k x) (eq : ∀ x, Q k (e x) = P x)
    (hh : 0 < siteAffinity P (Q k)) (hu : ∀ i, siteAffinity P (Q i) ≤ siteAffinity P (Q k))
    {O : ℕ → ℝ} (lo : ∀ n, overlap P (Q k) n / 2 ≤ O n)
    (hi : ∀ n, O n ≤ (∑ i, overlap P (Q i) n) / 2) :
    Tendsto (fun n => (O n)^((n:ℝ)⁻¹)) atTop (𝓝 (siteAffinity P (Q k))) := by
  apply sandwich_root (C := (Fintype.card I : ℝ)/2) hh
  · refine Eventually.of_forall fun n => (hi n).trans ?_
    have h : (∑ i, overlap P (Q i) n) ≤ ∑ _i : I, siteAffinity P (Q k)^n :=
      Finset.sum_le_sum fun i _ => (overlap_upper hp (hq i) n).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _) (hu i) n)
    apply le_trans (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · intro a ha ha'
    obtain ⟨m,hm,hm',hl⟩ := overlap_lower hp (hq k) e ep eq ha ha'
    refine ⟨1/4,by norm_num,?_⟩
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hm hm').eventually_lt_const
      (by norm_num : (0:ℝ) < 1/4)] with n h
    apply le_trans _ (lo n)
    apply le_trans _ (div_le_div_of_nonneg_right (hl n) (by norm_num : (0:ℝ) ≤ 2))
    nlinarith [mul_pos (pow_pos ha n) (show 0 < 1/4-m^n by linarith)]

end
end RenewalQEC.Distance
