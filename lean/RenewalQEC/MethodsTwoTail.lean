import RenewalQEC.MethodsTwoEnds

/-! # F.3. Both endpoint majorities are exponentially rare relative to one -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Ends

variable {m : ℕ} {p h v t : ℝ}

theorem base (hp : 0 < p) (hh : p < h) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t > 0, 0 < A p v t ∧ A p v t < B h p v t ∧
      A p v t * B h p v t < (1+t) * p * h := by
  obtain ⟨t,ht,ht'⟩ := exists_between (div_pos (sub_pos.mpr hh) hp)
  have he := (lt_div_iff₀ hp).mp ht'
  have hx : t * p * v < h-p :=
    (mul_lt_of_lt_one_right (mul_pos ht hp) hv.2).trans he
  have ha : 0 < A p v t := by
    have := hv.1
    unfold A
    positivity
  refine ⟨t,ht,ha,?_,?_⟩
  · unfold A B
    linarith [mul_nonneg (mul_pos ht hp).le (sub_nonneg.mpr hv.2.le)]
  · have hpos := mul_pos (mul_pos (mul_pos ht hp) (sub_pos.mpr hv.2)) (sub_pos.mpr hx)
    unfold A B
    linarith

theorem geometric (hp : 0 < p) (hh : p < h) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ m : ℕ, 0 ≤ both m h p v / majSum m p h ∧
      both m h p v / majSum m p h ≤ c * r ^ m := by
  obtain ⟨t,ht,ha,hab,he⟩ := base hp hh hv
  let a := A p v t
  let b := B h p v t
  have ha' : 0 < a := ha
  have hb : 0 < b := ha.trans hab
  have hh' := hp.trans hh
  have hu : 0 < 1 - a/b := sub_pos.mpr ((div_lt_one hb).mpr hab)
  let c := a / ((1 - a/b)*(1+t)*p)
  let r := a*b / ((1+t)*p*h)
  have hc : 0 < c := by unfold c; positivity
  have hr : 0 < r := by unfold r; positivity
  refine ⟨c,hc,r,⟨hr,(div_lt_one (by positivity : 0 < (1+t)*p*h)).mpr he⟩,fun m => ?_⟩
  obtain ⟨hl,hu'⟩ := bound m hp hh ⟨hv.1.le,hv.2.le⟩ ht.le
  have hmaj := top_le_maj m hp.le hh'.le
  have h0 := (top_pos m hp hh').trans_le hmaj
  refine ⟨div_nonneg hl h0.le,(div_le_iff₀ h0).mpr ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hmaj (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (1+t)^(m+1))
  refine (hu'.trans (maj_le_top m ha.le hab)).trans_eq ?_
  change topTerm m a b / (1-a/b) = _
  unfold c r topTerm
  rw [div_pow,mul_pow,mul_pow,mul_pow,pow_succ,pow_succ,pow_succ]
  field_simp

theorem vanishes (hp : 0 < p) (hh : p < h) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun m => both m h p v / majSum m p h) atTop (𝓝 0) := by
  obtain ⟨c,_,r,hr,he⟩ := geometric hp hh hv
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul c
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun m => (he m).1) (fun m => (he m).2)

theorem renewal_weight {K : ℕ} (hk : 0 < K) (x y : BitVecAt m) (h p v : ℝ) :
    iidMass (renewal K h p v) (boundaryHist K (zipEnds x y)) = weight h p v x y := by
  refine Finset.prod_congr rfl fun i _ => ?_
  change renewal K h p v (boundaryWord K (x i,y i)) = _
  cases x i <;> cases y i <;> simp [renewal,boundaryWord,site,single,cell,flat_ne hk]

theorem markov_loss {K : ℕ} (P Q : Law K m p) (hh : p < h)
    (hP : P.prob = renewal K h p v) (hQ : Q.prob = markov K h p) :
    P.boundaryLoss Q.opt = 2*(majSum m p h - both m h p v) := by
  rw [Law.boundaryLoss,← (zipEquiv m).sum_comp,Fintype.sum_prod_type,← xor_loss]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change P.loss Q.opt (boundaryHist K (zipEnds x y)) = _
  have he := Q.markov_decision hh hQ x y
  by_cases hx : majorBit x = majorBit y
  · rw [Law.loss,if_pos (not_ne_iff.mp (mt he.mp (not_not.mpr hx))),if_pos hx]
  rw [Law.loss,if_neg (he.mpr hx),if_neg hx,hP,renewal_weight P.posK]

end Ends
end
end RenewalQEC.Methods
