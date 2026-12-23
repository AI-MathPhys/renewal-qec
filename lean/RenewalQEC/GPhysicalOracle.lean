import RenewalQEC.GSquareBayes

/-! # G.5. The oracle exponent by same-law symmetry, without mixed-block gluing -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology SuppG
open scoped Classical
variable {p v q r : ℝ}

theorem from_overlap {B d a b : ℝ} {n k M : ℕ} (hb : b ≤ 0)
    (hd : 0 < d) (ha : 0 < a) (he : log a = (n:ℝ)*b)
    (hk : k*n ≤ side M) (h : d*(a^k/2) ≤ 2*B) :
    b + log (d/4)/(side M:ℝ) ≤ log B/(side M:ℝ) := by
  have h1 : d/4*a^k ≤ B := by linarith
  have h2 := log_le_log (by positivity) h1
  rw [log_mul (by positivity) (by positivity),log_pow,he,← mul_assoc] at h2
  have h3 : (k:ℝ)*n ≤ (side M:ℝ) := by exact_mod_cast hk
  have h4 := mul_le_mul_of_nonpos_right h3 hb
  have hs : 0 < (side M:ℝ) := by unfold side; positivity
  rw [le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
  linarith

theorem oracle_block (h : Params p v q r) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (T : Block p v v q r) (b : ℝ) (hb : b < T.g (1/2)) :
    ∀ᶠ M : ℕ in atTop, b < log (optimal M p v q r)/(side M:ℝ) := by
  obtain ⟨l,h1,h2⟩ := exists_between hb
  let n := height T.cut
  let a := exp ((n:ℝ)*l)
  have ht : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hl := h2.le.trans (T.sign h h.recur ht)
  have ha : 0 < a := exp_pos _
  have he : log a = (n:ℝ)*l := log_exp _
  have hv : a < blockH p v v q r (1/2) T.cut := by
    rw [← log_lt_log_iff ha (block_pos T.active _),he,mul_comm]
    exact (lt_div_iff₀ T.size).mp h2
  obtain ⟨K,hK⟩ := eventually_atTop.1 (T.overlap_floor h ha hv)
  obtain ⟨d,hd,hh⟩ := large_placement T h hq
  have hs : Tendsto (fun m => (side m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ side m by unfold side; omega) tendsto_id)
  let c := d^endBudget T.cut
  have hc : 0 < c := pow_pos hd.1 _
  have hf := (tendsto_const_nhds (x := log (c/4))).div_atTop hs
  filter_upwards [hh K,hf.eventually (lt_mem_nhds (show b-l < 0 by linarith))]
    with M hM hu
  obtain ⟨k,hk,hn,ho⟩ := hM
  have hx := (mul_le_mul_of_nonneg_left (hK k hk) hc.le).trans ho
  refine lt_of_lt_of_le ?_ (from_overlap hl hc ha he hn hx)
  change b-l < log (c/4)/(side M:ℝ) at hu
  linarith

theorem oracle_limit (h : Params p v q r) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    Tendsto (fun m => log (optimal m p v q r)/(side m:ℝ)) atTop
      (𝓝 (ceiling p v v q r (1/2))) := by
  have ht : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hf := physical_P4 h h.recur hq hh hr ht
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨_,⟨T,rfl⟩,hT⟩ := (block_lub h h.recur hh hr ht).exists_between hb
    exact oracle_block h hq T b hT.1
  filter_upwards [hf.eventually_lt_const hb] with m hm
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log (optimal_pos h hq m)
    (optimal_upper h m)) (Nat.cast_nonneg _)) hm

end
end RenewalQEC.Distance.Surface.Square
