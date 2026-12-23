import RenewalQEC.GPhysicalP7

/-! # G.5. The finite block profiles on their common support -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X : Type} [Fintype X] {a b : X → ℝ}

def shared (a b : X → ℝ) (t : ℝ) := ∑ i, commonWeight t (a i) (b i)

theorem shared_positive {t : ℝ} (h : 0 < shared a b t) (u : ℝ) : 0 < shared a b u := by
  have he : ∃ i, 0 < a i ∧ 0 < b i := by
    by_contra hn
    have hz (i) : commonWeight t (a i) (b i) = 0 :=
      if_neg (fun h' => hn ⟨i,h'⟩)
    simp [shared,hz] at h
  obtain ⟨i,hi⟩ := he
  refine lt_of_lt_of_le ?_ (single_le_sum
    (f := fun j => commonWeight u (a j) (b j)) (fun _ _ => common_nonneg _ _ _) (mem_univ i))
  change 0 < commonWeight u (a i) (b i)
  rw [commonWeight,if_pos hi]
  exact mul_pos (rpow_pos_of_pos hi.1 _) (rpow_pos_of_pos hi.2 _)

theorem shared_cont (a b : X → ℝ) : Continuous (shared a b) := by
  refine continuous_finsetSum _ fun i _ => ?_
  unfold commonWeight
  split
  · rename_i h
    simp only [weight,rpow_def_of_pos h.1,rpow_def_of_pos h.2]
    fun_prop
  · exact continuous_const

theorem blend {x y u t r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    commonWeight (r*t+(1-r)*u) x y =
      weight r (commonWeight t x y) (commonWeight u x y) := by
  unfold commonWeight
  split
  · rename_i h
    have he (v : ℝ) : weight v x y = exp (log x*v+log y*(1-v)) := by
      rw [weight,rpow_def_of_pos h.1,rpow_def_of_pos h.2,exp_add]
    rw [he,he,he,weight,rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),
      log_exp,log_exp,← exp_add]
    congr 1
    ring
  exact (null_weight le_rfl le_rfl Iff.rfl hr (lt_irrefl _)).symm

theorem shared_convex {t : ℝ} (h : 0 < shared a b t) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun u => log (shared a b u)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ r s hr hs he
  have hs' : s = 1-r := by linarith
  subst s
  have ht : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr,by linarith⟩
  have hu : shared a b (r*x+(1-r)*y) ≤ weight r (shared a b x) (shared a b y) := by
    simp only [shared,blend ht]
    exact holder ht (fun _ => common_nonneg _ _ _) (fun _ => common_nonneg _ _ _)
  simp only [smul_eq_mul]
  refine (log_le_log (shared_positive h _) hu).trans_eq ?_
  rw [weight,log_mul (rpow_pos_of_pos (shared_positive h x) _).ne'
    (rpow_pos_of_pos (shared_positive h y) _).ne',
    log_rpow (shared_positive h x),log_rpow (shared_positive h y)]

theorem shared_cap (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h1 : ∑ i, a i = 1) (h2 : ∑ i, b i = 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    shared a b t ≤ 1 := by
  refine le_trans ?_ ((holder ht ha hb).trans_eq (by rw [h1,h2]; simp [weight]))
  refine sum_le_sum fun i _ => ?_
  unfold commonWeight
  split
  · exact le_rfl
  exact mul_nonneg (rpow_nonneg (ha i) _) (rpow_nonneg (hb i) _)

theorem shared_log_cont {t : ℝ} (h : 0 < shared a b t) :
    Continuous (fun u => log (shared a b u)) :=
  (shared_cont a b).log (fun u => (shared_positive h u).ne')

end
end RenewalQEC.Distance.Surface
