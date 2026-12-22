import RenewalQEC.GOneBudget

/-! # G.3. Changing the recurrence in calibration and deployment together -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {m : ℕ} {v w ε : ℝ}

theorem net (he : 0 < ε) :
    ∃ S : Set ℝ, S.Finite ∧ S.Nonempty ∧ S ⊆ J ∧
      ∀ v ∈ J, ∃ w ∈ S, |v-w| < ε := by
  obtain ⟨S,hs,hf,h⟩ := finite_cover_balls_of_compact
    (show IsCompact J from isCompact_Icc) he
  have hh (v) (hv : v ∈ J) : ∃ w ∈ S, |v-w| < ε := by
    obtain ⟨w,hw,he'⟩ := Set.mem_iUnion₂.mp (h hv)
    exact ⟨w,hw,by rwa [Metric.mem_ball,Real.dist_eq] at he'⟩
  obtain ⟨w,hw,_⟩ := hh 0.03 OneRecord.leftJ
  exact ⟨S,hf,⟨w,hw⟩,hs,hh⟩

theorem atom_ratio (hv : v ∈ J) (hw : w ∈ J) (he : |v-w| < ε/100) (i : Site 2) :
    law v i ≤ exp ε * law w i := by
  have hp := lt_of_le_of_lt (abs_nonneg _) he
  have ht : 0 ≤ ε := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (TwoRecords.nn hw i))
  obtain ⟨h1,h2⟩ := abs_lt.mp he
  have h3 := hw.1
  have h4 := hw.2
  have h5 := hv.1
  classical
  unfold law source renewal site single
  push_cast
  split_ifs <;> nlinarith [mul_le_mul_of_nonneg_left h3 ht,mul_le_mul_of_nonneg_left h4 ht]

def factor (m : ℕ) (ε : ℝ) := exp ε ^ (2*m+1)

theorem word_ratio (hv : v ∈ J) (hw : w ∈ J) (he : |v-w| < ε/100)
    (x : Pattern 2 m) : iidMass (law v) x ≤ factor m ε * iidMass (law w) x := by
  have hh := prod_le_prod (s := univ) (fun i _ => TwoRecords.nn hv (x i))
    (fun i _ => atom_ratio hv hw he (x i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  exact hh

theorem risk_ratio (hv : v ∈ J) (hw : w ∈ J) (he : |v-w| < ε/100)
    (g : Row 2 m → Bool) :
    risk (table 2 m 0.03 v) (deterministicDecoder g) ≤
      factor m ε * risk (table 2 m 0.03 w) (deterministicDecoder g) := by
  rw [table,table,decision_sum,decision_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · rw [mul_zero]
  · exact word_ratio hv hw he x

theorem cal_ratio (hv : v ∈ J) (hw : w ∈ J) (he : |v-w| < ε/100)
    (x : Cal m) : cal m v x ≤ factor m ε ^ 2 * cal m w x := by
  have h1 (y : Row 2 m) : recordLaw 2 m 0.03 v y ≤ factor m ε*recordLaw 2 m 0.03 w y := by
    unfold recordLaw observed
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    split
    · exact word_ratio hv hw he z
    · rw [mul_zero]
  have hn := ((model.source_sampling interiorJ).samples_ok (2*m+1)).map (clean (n := 2*m))
  have hh := prod_le_prod (s := univ) (fun i _ => (hn _ hv).1 (x i)) (fun i _ => h1 (x i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  exact hh

theorem pay_ratio (hv : v ∈ J) (hw : w ∈ J) (he : |v-w| < ε/100)
    (g : Cal m → Row 2 m → Bool) :
    1+paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) v ≤
      factor m ε ^ 4*(1+paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) w) := by
  let T := table 2 m 0.03
  let R := fun v x => risk (T v) (deterministicDecoder (g x))
  let B := fun v => bayesRisk (T v)
  have hb (u) (hu : u ∈ J) : 0 < B u := model.pos (Set.Ioo_subset_Ico_self (interiorJ hu)) m
  have h1 : B w ≤ factor m ε*B v := by
    refine (bayesRisk_le_risk (T w) (deterministicDecoder (mapZero (T v)))).trans ?_
    have h := risk_ratio hw hv (by rwa [abs_sub_comm]) (mapZero (T v))
    rw [optimal_zero] at h
    exact h
  have eq (u) (hu : u ∈ J) :
      1+paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) u =
        ∑ x, cal m u x*(R u x/B u) := by
    have hp := (sampling m _ hu).2
    change 1+(∑ x, cal m u x*((R u x-B u)/B u)) = _
    simp only [sub_div,div_self (hb u hu).ne',mul_sub,mul_one,sum_sub_distrib,hp]
    ring
  rw [eq _ hv,eq _ hw,mul_sum]
  have hf : 0 < factor m ε := pow_pos (exp_pos _) _
  refine sum_le_sum fun x _ => ?_
  have hr : 0 ≤ R w x := (hb _ hw).le.trans (bayesRisk_le_risk _ _)
  have hr' : 0 ≤ R v x := (hb _ hv).le.trans (bayesRisk_le_risk _ _)
  have hu : R v x/B v ≤ factor m ε ^ 2*(R w x/B w) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (hb _ hv) (hb _ hw)]
    exact (mul_le_mul (risk_ratio hv hw he (g x)) h1 (hb _ hw).le
      (mul_nonneg hf.le hr)).trans_eq (by unfold R T; ring)
  exact (mul_le_mul (cal_ratio hv hw he x) hu (div_nonneg hr' (hb _ hv).le)
    (mul_nonneg (sq_nonneg _) ((sampling m _ hw).1 _))).trans_eq (by ring)

end
end RenewalQEC.Distance.TwoRecords
