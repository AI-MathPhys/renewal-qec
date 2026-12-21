import RenewalQEC.MethodsOverlapTilt

/-! # F.3. Exponential concentration under the overlap tilt -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Overlap

variable {X : Type*} [Fintype X] {P Q : X → ℝ}

def window (ν f : X → ℝ) (ε : ℝ) (d : ℕ) :=
  ∑ z : Fin d → X, if |∑ i, f (z i)| ≤ ε * d then iidMass ν z else 0

theorem concentrate {ν f : X → ℝ} (hn : ∑ x, ν x = 1) (hv : ∀ x, 0 ≤ ν x)
    (hf : ∑ x, ν x * f x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ d : ℕ,
      1 - 2 * m ^ d ≤ window ν f ε d ∧ window ν f ε d ≤ 1 := by
  let g := fun x (i : Bool) => if i then f x else -f x
  let R := fun x i => Real.exp (g x i - ε)
  have hR (x i) : 0 ≤ R x i := (Real.exp_pos _).le
  have h (i : Bool) : favorable ν (fun x => R x i) := by
    refine Or.inr ⟨fun _ => Real.exp_pos _,?_⟩
    simp only [R,Real.log_exp,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hn,one_mul]
    cases i <;> simp [g,Finset.sum_neg_distrib,hf,he]
  obtain ⟨t,m,ht,_,hm,hm',hl⟩ := common_tilt hv hn hR h
  refine ⟨m,hm,hm',fun d => ?_⟩
  let B := fun i (z : Fin d → X) => iidMass ν z * (∏ j, R (z j) i) ^ t
  have hc (i) : ∑ z, B i z ≤ m ^ d := iid_moment hv hR hl (fun _ => i)
  have he' (z : Fin d → X) (i : Bool) (hi : ε * d ≤ ∑ j, g (z j) i) :
      iidMass ν z ≤ B i z := by
    have hr : 1 ≤ ∏ j, R (z j) i := by
      unfold R
      rw [← Real.exp_sum,Real.one_le_exp_iff,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (d : ℝ)]
      exact sub_nonneg.mpr hi
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => hv _) (Real.one_le_rpow hr ht.le)
  constructor
  · have hs : 1 - 2 * m ^ d ≤ ∑ z : Fin d → X, (iidMass ν z - (B true z + B false z)) := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,iid_one hn]
      linarith [hc true,hc false]
    apply hs.trans
    refine Finset.sum_le_sum fun z _ => ?_
    have hb (i) : 0 ≤ B i z := mul_nonneg (Finset.prod_nonneg fun _ _ => hv _)
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => hR _ _) _)
    split
    · exact sub_le_self _ (add_nonneg (hb true) (hb false))
    · rename_i hbad
      rw [abs_le,not_and_or] at hbad
      apply sub_nonpos.mpr
      rcases hbad with hbad|hbad
      · apply le_add_of_nonneg_of_le (hb true)
        apply he'
        simp only [g,Bool.false_eq_true,if_false,Finset.sum_neg_distrib]
        linarith
      · apply le_add_of_le_of_nonneg _ (hb false)
        exact he' z true (le_of_not_ge hbad)
  · rw [← iid_one (n := d) hn]
    refine Finset.sum_le_sum fun z _ => ?_
    split
    · exact le_rfl
    · exact Finset.prod_nonneg fun _ _ => hv _

theorem weak_law (hh : 0 < siteAffinity P Q)
    (e : X ≃ X) (ep : ∀ x, P (e x) = Q x) (eq : ∀ x, Q (e x) = P x)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (window (tilt P Q) (logRatio P Q) ε) atTop (𝓝 1) := by
  obtain ⟨m,hm,hm',h⟩ := concentrate (tilt_norm hh)
    (fun _ => div_nonneg (Real.sqrt_nonneg _) hh.le) (centered e ep eq) he
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hm hm').const_mul 2).const_sub 1
  rw [mul_zero,sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun _ => (h _).1) (fun _ => (h _).2)

end Overlap
end
end RenewalQEC.Methods
