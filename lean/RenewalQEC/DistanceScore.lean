import RenewalQEC.DistanceIdeal

/-! # F.3. One-site likelihood moments for a mismatched decision -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def pairTest (a b A B t : ℝ) := a * (B/A)^t + b * (A/B)^t

theorem score_sum (hk : 0 < K) (a b c p A B C t : ℝ) (ht : 0 < t) (u : Mask K) :
    ∑ z, scoreRatio (site K a b c p) (site K A B C p) u t z =
    pairTest a (single b p u) A (single B p u) t +
    pairTest c (single b p (complement u)) C (single B p (complement u)) t := by
  let P := site K a b c p
  let Q := site K A B C p
  let f := scoreRatio P Q u t
  let e : Mask K ≃ Mask K := ⟨mx u, mx u, mx_cancel u, mx_cancel u⟩
  have he : ∑ z, f z = ∑ x, (f (x,false) + f (e x,true)) := by
    rw [Finset.sum_add_distrib,show (∑ x, f (e x,true)) = ∑ x, f (x,true) from
      e.sum_comp (fun x => f (x,true)),← Finset.sum_add_distrib,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_bool, add_comm]
  let g := fun x => f (x,false)+f (e x,true)
  have hf (x) : g x = pairTest (P (x,false)) (P (mx u x,true)) (Q (x,false)) (Q (mx u x,true)) t := by
    simp [g,f,e,scoreRatio,pairTest,flipSite,mx_cancel]
  have hg (x) : g x = (if x = flat K false then g (flat K false) else 0) +
      (if x = flat K true then g (flat K true) else 0) := by
    by_cases h : x = flat K false
    · simp [h,(flat_ne hk).symm]
    by_cases h' : x = flat K true
    · simp [h',flat_ne hk]
    rw [if_neg h,if_neg h',hf]
    simp [P,Q,site,h,h',pairTest,Real.zero_rpow ht.ne']
  rw [he]
  change ∑ x, g x = _
  rw [Finset.sum_congr rfl (fun x _ => hg x),Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hf, (mx_const u).1, (mx_const u).2]
  simp [P,Q,site,flat_ne hk]

theorem ratio_power {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    ∃ t : ℝ, 0 < t ∧ x^t = y := by
  refine ⟨Real.log y / Real.log x, div_pos_of_neg_of_neg
    (Real.log_neg hy hy') (Real.log_neg hx hx'),?_⟩
  rw [Real.rpow_def_of_pos hx,mul_div_cancel₀ _ (Real.log_neg hx hx').ne,Real.exp_log hy]

theorem reciprocal_test {A B t r : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : (B/A)^t = r) : (A/B)^t = r⁻¹ := by
  rw [← h,← Real.inv_rpow (div_nonneg hb ha), inv_div]

theorem endpoint_test {h p v A B C : ℝ} (hp : 0 < p) (hh : p < h)
    (h1 : B/A = p/h) (h2 : C/B = p/h) :
    pairTest (h-p*(1-v)) (p*(1-v)) A B (1/2) +
    pairTest (p*v) (p*(1-v)) C B (1/2) = 2*Real.sqrt (h*p) := by
  have hh' := hp.trans hh
  have h3 : A/B = h/p := by rw [← inv_div, h1, inv_div]
  have h4 : B/C = h/p := by rw [← inv_div, h2, inv_div]
  rw [pairTest,pairTest,h1,h2,h3,h4,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    Real.sqrt_div hp.le,Real.sqrt_div hh'.le,Real.sqrt_mul hh'.le]
  have hs := Real.sqrt_pos.mpr hp
  have ht := Real.sqrt_pos.mpr hh'
  field_simp
  rw [Real.sq_sqrt hh'.le,Real.sq_sqrt hp.le]
  ring

theorem balanced_value {h p : ℝ} (hp : 0 < p) (hh : p < h) :
    h*Real.sqrt (p/h) + p*(Real.sqrt (p/h))⁻¹ = 2*Real.sqrt (h*p) := by
  have hh' := hp.trans hh
  have hs := Real.sqrt_pos.mpr hp
  have ht := Real.sqrt_pos.mpr hh'
  rw [Real.sqrt_div hp.le,Real.sqrt_mul hh'.le,inv_div]
  field_simp
  rw [Real.sq_sqrt hh'.le,Real.sq_sqrt hp.le]
  ring

theorem score_bound (hk : 0 < K) {h p v : ℝ} (hp : 0 < p) (hh : 2*p < h)
    (hv' : v < 1) (u : Mask K) :
    ∃ t : ℝ, 0 < t ∧ ∑ z, scoreRatio (renewal K h p v) (markov K h p) u t z ≤
      2*Real.sqrt (h*p) := by
  have hh' : p < h := by linarith
  have hh0 := hp.trans hh'
  let A := h-p*(1-p/(h+p))
  let B := p*(1-p/(h+p))
  let C := p*(p/(h+p))
  have hc : 0 < C := by unfold C; positivity
  have hc' : C < p := mul_lt_of_lt_one_right hp ((div_lt_one (by positivity)).mpr (by linarith))
  have hb : 0 < B := by unfold B; unfold C at hc'; nlinarith
  have ha' : p < A := by unfold A; unfold C at hc; nlinarith
  have ha := hp.trans ha'
  have hs (t : ℝ) (ht : 0 < t) := score_sum hk (h-p*(1-v)) (p*(1-v)) (p*v) p A B C t ht u
  by_cases h0 : u = flat K false ∨ u = flat K true
  · refine ⟨1/2,by norm_num,?_⟩
    have h1 : B/A = p/h := by rw [div_eq_div_iff ha.ne' hh0.ne']; unfold A B; field_simp; ring
    have h2 : C/B = p/h := by rw [div_eq_div_iff hb.ne' hh0.ne']; unfold C B; field_simp; ring
    have he (b : ℝ) : single b p u = b := by simp [single,h0]
    have he' (b : ℝ) : single b p (complement u) = b := by
      rcases h0 with rfl|rfl
      · change single b p (flat K true) = b; simp [single]
      · change single b p (flat K false) = b; simp [single]
    apply le_of_eq
    apply (hs _ (by norm_num)).trans
    rw [he,he,he',he']
    exact endpoint_test hp hh' h1 h2
  have h0' : ¬(complement u = flat K false ∨ complement u = flat K true) := by
    rintro (hx|hx)
    · exact h0 (Or.inr (by funext i; have := congrFun hx i; simpa [complement,flat] using this))
    · exact h0 (Or.inl (by funext i; have := congrFun hx i; simpa [complement,flat] using this))
  have hr : 0 < Real.sqrt (p/h) := by positivity
  have hr' : Real.sqrt (p/h) < 1 := (Real.sqrt_lt' zero_lt_one).mpr
    (by simpa using (div_lt_one hh0).mpr hh')
  by_cases hi : interior u
  · have hn : ¬ interior (complement u) := by
      intro h
      have := (interior_ends h hk).1
      simp [complement,(interior_ends hi hk).1] at this
    obtain ⟨t,ht,he⟩ := ratio_power (div_pos hp ha) ((div_lt_one ha).mpr ha') hr hr'
    refine ⟨t,ht,(hs _ ht).le.trans ?_⟩
    simp only [single, h0,h0',hi,hn,↓reduceIte,pairTest,he,reciprocal_test ha.le hp.le he,
      zero_div,Real.zero_rpow ht.ne',zero_mul,mul_zero,add_zero]
    rw [← balanced_value hp hh']
    exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hr.le) le_rfl
  obtain ⟨t,ht,he⟩ := ratio_power (div_pos hc hp) ((div_lt_one hp).mpr hc') hr hr'
  refine ⟨t,ht,(hs _ ht).le.trans ?_⟩
  by_cases hi' : interior (complement u)
  · simp only [single, h0,h0',hi,hi',↓reduceIte,pairTest,he,reciprocal_test hp.le hc.le he,
      zero_div,Real.zero_rpow ht.ne',zero_mul,mul_zero,zero_add]
    rw [← balanced_value hp hh',add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right hh'.le hr.le)
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hv'.le) (by positivity))
  · simp [single,h0,h0',hi,hi',pairTest,Real.zero_rpow ht.ne']

theorem markov_upper (hk : 0 < K) {h p v : ℝ} (hp : 0 < p) (hh : 2*p < h)
    (hv : 0 < v) (hv' : v < 1) :
    ∃ C : ℝ, ∀ n, deploy (renewal K h p v) (markov K h p) 0 n ≤
      C*(2*Real.sqrt (h*p))^(n+1) := by
  have hh' : p < h := by linarith
  have hh0 := hp.trans hh'
  have hm : 0 < p/(h+p) := by positivity
  have hm' : p/(h+p) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs (z : Site K) : 0 < renewal K h p v z → 0 < markov K h p z := by
    have ha : 0 < h-p*(1-p/(h+p)) := by nlinarith
    have hb := mul_pos hp (sub_pos.mpr hm')
    have hc := mul_pos hp hm
    unfold markov renewal site single
    split_ifs <;> intro h0 <;> assumption
  choose t ht hu using score_bound hk hp hh hv'
  exact ⟨_,ideal_union (renew_nn hp hh' hv hv') (markov_nn hp hh') hs t ht hu⟩

end
end RenewalQEC.Distance
