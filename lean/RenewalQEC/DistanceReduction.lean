import RenewalQEC.DistanceDual

/-! # F.1. A minimax limit for full finite experiments -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {Y : Type} [Fintype Y]

theorem dual_filter {ι : Type} {l : Filter ι} (A B : ι → Y → Bool → ℝ) {a b h s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hA : Tendsto (fun p => bayesRisk (A p)) l (𝓝 a))
    (hB : Tendsto (fun p => bayesRisk (B p)) l (𝓝 b))
    (hh : Tendsto (fun p => surcharge (A p) (B p) s 1) l (𝓝 h))
    (hu : Tendsto (fun p => surcharge (A p) (B p) (2*s) 1) l (𝓝 h))
    (hv : Tendsto (fun p => surcharge (A p) (B p) s 2) l (𝓝 h)) :
    Tendsto (fun p => minimax (A p) (B p)) l (𝓝 (h/(s*a+b))) := by
  let t := s*a/(s*a+b)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : upperMix s t a b h h h = h/(s*a+b) := by
    unfold upperMix t
    apply max_eq_iff.mpr
    left; constructor
    · field_simp; ring
    · exact le_of_eq (by field_simp; ring)
  have hl := hh.div ((hA.const_mul s).add hB) (by positivity)
  have h1 := (((hu.sub hh).const_mul (1-t)).add (hv.const_mul t)).div
    (hA.const_mul s) (by positivity)
  have h2 := ((hu.const_mul (1-t)).add ((hv.sub hh).const_mul t)).div hB hb.ne'
  have hg := h1.max h2
  unfold upperMix at he
  rw [he] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hg ?_ ?_
  · filter_upwards [hA.eventually (lt_mem_nhds ha),hB.eventually (lt_mem_nhds hb)] with p hx hy
    exact dual_lower _ _ hs hx hy
  · filter_upwards [hA.eventually (lt_mem_nhds ha),hB.eventually (lt_mem_nhds hb)] with p hx hy
    exact dual_upper _ _ hs ht ht' hx hy

theorem dual_limit (A B : ℝ → Y → Bool → ℝ) {a b h s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hA : Tendsto (fun p => bayesRisk (A p)) (𝓝[>] 0) (𝓝 a))
    (hB : Tendsto (fun p => bayesRisk (B p)) (𝓝[>] 0) (𝓝 b))
    (hh : Tendsto (fun p => surcharge (A p) (B p) s 1) (𝓝[>] 0) (𝓝 h))
    (hu : Tendsto (fun p => surcharge (A p) (B p) (2*s) 1) (𝓝[>] 0) (𝓝 h))
    (hv : Tendsto (fun p => surcharge (A p) (B p) s 2) (𝓝[>] 0) (𝓝 h)) :
    Tendsto (fun p => minimax (A p) (B p)) (𝓝[>] 0) (𝓝 (h/(s*a+b))) :=
  dual_filter A B ha hb hs hA hB hh hu hv

theorem scale_relative (A B : Y → Bool → ℝ) {c : ℝ} (hc : 0 < c) :
    minimax (fun y l => A y l / c) (fun y l => B y l / c) = minimax A B := by
  have he (W : Y → Bool → ℝ) (δ : RandomizedDecoder Y Bool) :
      (risk (fun y l => W y l / c) δ - bayesRisk (fun y l => W y l / c)) /
      bayesRisk (fun y l => W y l / c) = (risk W δ - bayesRisk W) / bayesRisk W := by
    have h1 : bayesRisk (fun y l => W y l / c) = bayesRisk W / c := by
      rw [bayesRisk_bool,bayesRisk_bool,Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases le_total (W y false) (W y true) with h|h
      · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hc.le)]
      · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hc.le)]
    have h2 : risk (fun y l => W y l / c) δ = risk W δ / c := by
      simp only [risk,Finset.sum_div,div_mul_eq_mul_div]
    rw [h1,h2,← sub_div,div_div_div_cancel_right₀ hc.ne']
  unfold minimax
  congr 2
  funext δ
  rw [relative,he,he]; rfl

variable {m : ℕ}

theorem coeff_pos (hk : 2 ≤ K) (m : ℕ) :
    0 < Nrows m ∧ 0 < Jrows m ∧ 0 < baseA K ∧ 0 < baseB K m ∧ 0 < switchB m := by
  have hn : 0 < Nrows m := by unfold Nrows; exact_mod_cast Nat.choose_pos (by omega : m+1 ≤ 2*m+1)
  have hj : 0 < Jrows m := by unfold Jrows; split <;> positivity
  have hx : 0 < xB m := by unfold xB; positivity
  have hc : 1 < cB m := by unfold cB mult; split <;> norm_num
  have hk' : 1 < (K:ℝ) := by exact_mod_cast (by omega : 1 < K)
  refine ⟨hn,hj,by unfold baseA; positivity,?_,mul_pos (sub_pos.mpr hc) hx⟩
  exact add_pos (sub_pos.mpr hk') (by positivity : 0 < (2+Jrows m)*xB m)

theorem table_limits (hk : 2 ≤ K) (hm : 0 < m) :
    Tendsto (fun p => bayesRisk (tableA K m p)) (𝓝[>] 0) (𝓝 (Nrows m*baseA K)) ∧
    Tendsto (fun p => bayesRisk (tableB K m p)) (𝓝[>] 0) (𝓝 (Nrows m*baseB K m)) := by
  have hk' : 0 < K := by omega
  have hs := (coeff_pos hk m).2.2.2.2
  constructor
  · simpa [combo,bayesRisk_bool,mixture] using combo_limit hk' hm (a := 1) (b := 0) zero_le_one le_rfl
  · simpa [combo,bayesRisk_bool,mixture,min_eq_left hs.le] using combo_limit hk' hm (a := 0) (b := 1) le_rfl zero_le_one

theorem charge_limit (hk : 2 ≤ K) (hm : 0 < m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun p => surcharge (tableA K m p) (tableB K m p) a b) (𝓝[>] 0)
      (𝓝 (Nrows m*Jrows m*min a (b*switchB m))) := by
  obtain ⟨hA,hB⟩ := table_limits hk hm
  have h := (combo_limit (show 0 < K by omega) hm ha hb).sub
    ((hA.const_mul a).add (hB.const_mul b))
  convert h using 2
  ring

def idealPenalty (K m : ℕ) (p : ℝ) :=
  minimax (experiment (source K p p) 0 (2*m)) (experiment (source K p (3/4)) 0 (2*m))

theorem full_limit (hk : 2 ≤ K) (hm : 0 < m) :
    Tendsto (idealPenalty K m) (𝓝[>] 0)
      (𝓝 (Jrows m*switchB m/(switchB m*baseA K+baseB K m))) := by
  obtain ⟨hn,hj,ha,hb,hs⟩ := coeff_pos hk m
  obtain ⟨hA,hB⟩ := table_limits hk hm
  have hh := charge_limit hk hm hs.le zero_le_one
  have hu := charge_limit hk hm (show 0 ≤ 2*switchB m by positivity) zero_le_one
  have hv := charge_limit hk hm hs.le (show (0:ℝ) ≤ 2 by norm_num)
  rw [one_mul,min_self] at hh
  rw [one_mul,min_eq_right (by linarith : switchB m ≤ 2*switchB m)] at hu
  rw [min_eq_left (by linarith : switchB m ≤ 2*switchB m)] at hv
  have ht := dual_limit (tableA K m) (tableB K m) (mul_pos hn ha) (mul_pos hn hb) hs
    hA hB hh hu hv
  rw [show Nrows m*Jrows m*switchB m/(switchB m*(Nrows m*baseA K)+Nrows m*baseB K m) =
    Jrows m*switchB m/(switchB m*baseA K+baseB K m) by field_simp] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact scale_relative _ _ (pow_pos (show 0 < p from hp) (m+1))

/-- Theorem S9 for the two original joint likelihood tables at distance 2m+1. -/
theorem S9 (hk : 2 ≤ K) (hm : 0 < m) :
    Tendsto (idealPenalty K m) (𝓝[>] 0)
      (𝓝 (if m = 1 then 10/(21*(K:ℝ)-7) else penalty K (m+1))) := by
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have h : (0:ℝ) < K-1 := by linarith
  have h' : (0:ℝ) < K := by linarith
  convert full_limit hk hm using 2
  by_cases he : m = 1
  · subst m
    norm_num [Jrows,switchB,baseA,baseB,cB,xB,mult]
    have h0 : 0 < 21*(K:ℝ)-7 := by linarith
    field_simp
    ring
  · simp only [if_neg he,Jrows,switchB,baseA,baseB,cB,xB,mult,penalty,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,one_div,inv_pow]
    norm_num
    field_simp
    ring


end
end RenewalQEC.Distance
