import RenewalQEC.GLineRegular

/-! # G.4. Existence of the arbitrary-weight overlap exponent by subadditivity -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

def bill (v w q r b c : ℝ) (n : ℕ) := log (test n v w q r (n*b) (n*c))

theorem bill_limit (hv : Valid v q r) (hw : Valid w q r) (b c : ℝ) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => bill v w q r b c n/(n:ℝ)) atTop (𝓝 a) ∧
      ∀ n : ℕ, 0 < n → (bill v w q r b c n + log (4*q^2))/n ≤ a := by
  let f := fun n => -(bill v w q r b c n + log (4*q^2))
  let g := fun n => log (H n v w q r 0) + log (4*(1-q)^2) - n*c
  have hp := hv.early.1
  have hq : 0 < 1-q := by linarith [hv.early.2]
  have ht : (0:ℝ) ∈ rangeT := ⟨le_rfl,zero_le_one⟩
  have hf : Subadditive f := by
    intro n k
    have hh := log_le_log (mul_pos (by positivity : 0 < 4*q^2)
      (mul_pos (test_pos hv hw n (n*b) (n*c)) (test_pos hv hw k (k*b) (k*c))))
      (test_cut hv hw n k _ _ _ _)
    rw [log_mul (by positivity) (mul_pos (test_pos hv hw _ _ _) (test_pos hv hw _ _ _)).ne',
      log_mul (test_pos hv hw _ _ _).ne' (test_pos hv hw _ _ _).ne'] at hh
    simp only [f,bill,Nat.cast_add,add_mul]
    linarith
  have hg : Subadditive g := by
    intro n k
    simp only [g,Nat.cast_add,add_mul]
    linarith [(log_cut hv hw ht n k).2]
  have hb : BddBelow (Set.range fun n => f n/(n:ℝ)) := by
    refine bounded_quotient hg (fun n => ?_)
    have hl := test_upper hv hw ht n (n*b) (n*c)
    simp only [normalized] at hl
    unfold f bill g
    linarith [log_le_log (by positivity : 0 < 4*q^2)
      (show 4*q^2 ≤ 4*(1-q)^2 by nlinarith [hv.early.2])]
  refine ⟨-hf.lim,?_,?_⟩
  · have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hh := (hf.tendsto_lim hb).neg.sub ((tendsto_const_nhds (x := log (4*q^2))).div_atTop hd)
    rw [sub_zero] at hh
    exact hh.congr (fun n => by unfold f; ring)
  intro n hn
  have hh := hf.lim_le_div hb hn.ne'
  unfold f at hh
  rw [neg_div] at hh
  linarith

theorem bill_upper (hv : Valid v q r) (hw : Valid w q r) {a b c : ℝ}
    (ha : Tendsto (fun n : ℕ => bill v w q r b c n/(n:ℝ)) atTop (𝓝 a)) :
    a ≤ rate v w q r b c := by
  obtain ⟨t,ht,_,he⟩ := rate_at hv hw b c
  rw [he,normalized]
  refine le_of_tendsto_of_tendsto ha (((slope_limit hv hw ht).1.sub_const (t*b)).sub_const
    ((1-t)*c)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change bill v w q r b c n/(n:ℝ) ≤ log (H n v w q r t)/n-t*b-(1-t)*c
  rw [div_le_iff₀ hp,sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
  refine (test_upper hv hw ht n (n*b) (n*c)).trans_eq ?_
  simp only [normalized]; ring

end
end RenewalQEC.Distance.Surface.Line
