import RenewalQEC.DistancePairing

/-! # F.3–4. Lower bounds by pairing histories under constant odd shifts -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def shifted (P : Site K → ℝ) (u : Mask K) (z : Site K) := P (flipSite u z)
def oracle (P : Site K → ℝ) (q : ℝ) (n : ℕ) := bayesRisk (experiment P q n)

theorem constant_diff (x : Chain K n) (u : Mask K) :
    diff (translate (fun _ => u) x) = diff x := by
  funext j i
  change ((u i ^^ x j.castSucc i) ^^ (u i ^^ x j.succ i)) = (x j.castSucc i ^^ x j.succ i)
  cases hu : u i <;> simp

theorem chain_floor (P : Site K → ℝ) (u : Mask K)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    overlap P (shifted P u) (n+1) ≤ 2 * oracle P q n := by
  let m (t : Terminal n) (x : Chain K n) := min (prior P t x) (prior (shifted P u) t x)
  have hm (s : Fin n → Bool) (y : Fin n → Mask K) (b : Bool) :
      ∑ x, m (terminalEquiv n (s,b)) x * channel q x y ≤
        min (experiment P q n (s,y) false) (experiment P q n (s,y) true) := by
    have h1 : ∑ x, m (terminalEquiv n (s,b)) x * channel q x y ≤
        experiment P q n (s,y) b := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (channel_nn hq x y)
    have h2 : ∑ x, m (terminalEquiv n (s,b)) x * channel q x y ≤
        experiment P q n (s,y) (!b) := by
      rw [experiment, ← (translate (n := n) (fun _ => u)).sum_comp]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [history, show channel q (translate (fun _ => u) x) y = channel q x y by
        unfold channel; rw [constant_diff]]
      apply mul_le_mul_of_nonneg_right _ (channel_nn hq x y)
      apply (min_le_right _ _).trans
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro i _
      simp [shifted, flipSite, translate, terminal_flip, mx_cancel]
    cases b
    · exact le_min h1 h2
    · exact le_min h2 h1
  calc
    _ = ∑ t, ∑ x, m t x := by
      rw [overlap, ← (unpack K n).sum_comp, Fintype.sum_prod_type]
      rfl
    _ = ∑ s, ∑ y, ∑ b, ∑ x, m (terminalEquiv n (s,b)) x * channel q x y := by
      rw [← (terminalEquiv n).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm (f := fun y b => ∑ x, m (terminalEquiv n (s,b)) x * channel q x y)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, channel_sum, mul_one]
    _ ≤ _ := by
      rw [oracle, bayesRisk_bool, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Fintype.sum_bool, two_mul]
      exact add_le_add (hm s y true) (hm s y false)

theorem oracle_positive {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) {u : Mask K}
    (hu : 0 < oddAffinity P P u) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 < oracle P q n := by
  have hh : ∃ z, 0 < P z * shifted P u z := by
    by_contra! h
    apply (not_le.mpr hu)
    exact Finset.sum_nonpos fun z _ => (Real.sqrt_eq_zero_of_nonpos (h z)).le
  obtain ⟨z,hz⟩ := hh
  have h1 := pos_of_mul_pos_left hz (hp _)
  have h2 := pos_of_mul_pos_right hz (hp _)
  have he : 0 < overlap P (shifted P u) (n+1) :=
    Finset.sum_pos' (fun x _ => le_min (Finset.prod_nonneg fun _ _ => hp _)
      (Finset.prod_nonneg fun _ _ => hp _)) ⟨fun _ => z, Finset.mem_univ _,
      lt_min (Finset.prod_pos fun _ _ => h1) (Finset.prod_pos fun _ _ => h2)⟩
  linarith [chain_floor P u hq n]

/-- Every strictly smaller positive base gives an eventual floor, for any
fixed q. Distance is n+1, the proof absorbs the constant prefactor. -/
theorem oracle_eventual {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) {u : Mask K}
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 < s) (hu : s < oddAffinity P P u) :
    ∀ᶠ n in atTop, s^n ≤ oracle P q n := by
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  have ha0 := hs.trans ha
  obtain ⟨m,hm,hm',hl⟩ := overlap_lower hp (Q := shifted P u) (fun z => hp _)
    (flipSite u) (fun _ => rfl) (fun z => by simp [shifted,flipSite,mx_cancel]) ha0 ha'
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs.le ha0.le)
    ((div_lt_one ha0).mpr ha)).eventually_lt_const (by positivity : 0 < a/4),
    (tendsto_pow_atTop_nhds_zero_of_lt_one hm hm').eventually_lt_const
      (by norm_num : (0:ℝ) < 1/4)] with n h1 h2
  rw [div_pow, div_lt_iff₀ (pow_pos ha0 n)] at h1
  have h3 : m^(n+1) ≤ m^n := pow_le_pow_of_le_one hm hm'.le (by omega)
  have h4 := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-2*m^(n+1) by linarith)
    (pow_pos ha0 (n+1)).le
  have h5 := h4.trans ((hl (n+1)).trans (chain_floor P u hq n))
  rw [pow_succ] at h5
  linarith

theorem chain_oracle_upper {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {H : ℝ} (hh : 0 ≤ H)
    (hu : ∀ u, oddAffinity P P u ≤ H) (n : ℕ) :
    oracle P q n ≤ (∑ i, oddAffinity P P i) * (oracleRate K H q)^n :=
  oracle_paths (β := alpha q) (by unfold alpha; positivity) hh (odd_nn _ _) hu _
    (experiment_nn hp hq n) (chain_transfer hp hp hq n)

end
end RenewalQEC.Distance
