import RenewalQEC.GExposed

/-! # G.5. P7 with a selected admissible rectangle on the measured square -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def height (i : Choice m) := i.1.2.val+1-i.1.1.val

def admissible (i : Choice m) := i.1.1 ≤ i.1.2 ∧
  side m ≤ height i + 2*depth m ∧ odd i.2.1 ∧ odd i.2.2

theorem realized {i : Choice m} {s : Pair m} {C : ℕ} (he : realizes C i s) :
    admissible i := by
  obtain ⟨⟨_,_,ha,hb,h1,h2,_⟩,he1,he2⟩ := he
  exact ⟨ha,hb,he1 ▸ h1,he2 ▸ h2⟩

def contribution (p v w q r t : ℝ) (C : ℕ) (i : Choice m) :=
  ∑ z : Out m × Pair m, if realizes C i (coupled z.2) then tiltMass m p v w q r t z else 0

theorem physical_P7 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∃ i ∈ choices m (cap C m), admissible i ∧ 0 < blockH p v w q r t i ∧
        (1-exp (-(side m:ℝ)))*H m p v w q r t ≤
          ((choices m (cap C m)).card:ℝ)*blockH p v w q r t i := by
  obtain ⟨C,hC⟩ := physical_union h hw hh hr
  refine ⟨C,fun m t ht => ?_⟩
  let S := choices m (cap C m)
  let f := @contribution m p v w q r t C
  have hu : 1-exp (-(side m:ℝ)) ≤ ∑ i ∈ S, f i := hC m t ht
  have hp : 0 < 1-exp (-(side m:ℝ)) := sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_neg_of_pos (by unfold side; positivity)))
  have hn : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hu
    exact (not_le.mpr hp) hu
  obtain ⟨i,hi,hm⟩ := exists_max_image S f hn
  have h1 := hu.trans (sum_le_sum hm)
  rw [sum_const,nsmul_eq_mul] at h1
  have hf := pos_of_mul_pos_right (hp.trans_le h1) (by positivity : 0 ≤ (S.card:ℝ))
  have ha : admissible i := by
    by_contra he
    exact (ne_of_gt hf) (sum_eq_zero fun z _ => if_neg fun hx => he (realized hx))
  have he : H m p v w q r t*f i ≤ blockH p v w q r t i := event_bound h hw ht C i
  have hv := H_pos h hw ht m
  refine ⟨i,hi,ha,(mul_pos hv hf).trans_le he,?_⟩
  refine (mul_le_mul_of_nonneg_right h1 hv.le).trans ?_
  rw [mul_assoc,mul_comm (f i)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end RenewalQEC.Distance.Surface.Square
