import RenewalQEC.DistanceScore

/-! # F.3. Near-balanced sampling for an arbitrary true endpoint rate -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def tiltedSite (v x l : ℝ) (z : Boundary) := bern x z.1 * bern (if z.1 then v else l) z.2
def meanEnd (v x l : ℝ) := x*v+(1-x)*l
theorem tiltedSite_one (v x l : ℝ) : ∑ z, tiltedSite v x l z = 1 := by
  simp [Fintype.sum_prod_type, tiltedSite, bern]
  ring

theorem tiltedSite_pos {v x l : ℝ} (hv : 0 < v) (hv' : v < 1) (hx : 1/2 < x) (hx' : x < 1) (hl : 0 < l) (hl' : l < 1)
    (z : Boundary) : 0 < tiltedSite v x l z := by
  have hx0 : 0 < x := by linarith
  have hx1 := sub_pos.mpr hx'
  have hl1 := sub_pos.mpr hl'
  have hv1 := sub_pos.mpr hv'
  rcases z with ⟨_ | _, _ | _⟩ <;> simp [tiltedSite, bern] <;> positivity

theorem general_signs {v x l h p : ℝ} (hp : 0 < p) (hh : p < h)
    (hx : 1/2 < x) (hy : meanEnd v x l < 1/2) :
    favorable (tiltedSite v x l) (zeroShift h p) ∧ favorable (tiltedSite v x l) (bothShift h p) := by
  have hh0 := hp.trans hh
  have hlog := Real.log_pos ((one_lt_div hp).mpr hh)
  have he : Real.log (p/h) = -Real.log (h/p) := by rw [← Real.log_inv, inv_div]
  constructor
  · refine Or.inr ⟨fun z => by unfold zeroShift; split <;> positivity, ?_⟩
    apply lt_of_eq_of_lt _ (mul_neg_of_neg_of_pos (show 1-2*x < 0 by linarith) hlog)
    simp [Fintype.sum_prod_type, tiltedSite, bern, zeroShift, he]
    ring
  · refine Or.inr ⟨fun z => by unfold bothShift; split <;> positivity, ?_⟩
    apply lt_of_eq_of_lt _ (mul_neg_of_neg_of_pos (show 2*meanEnd v x l-1 < 0 by linarith) hlog)
    simp [Fintype.sum_prod_type, tiltedSite, bern, bothShift, meanEnd, he]
    ring

theorem tilted_change_sign {v a h p x : ℝ} (ha : 0 < a) (hp : 0 < p) (hh : 0 < h)
    (hx : 1/2 < x) (hx' : x < 1) (hs : changeLog a h p x < 0) (l : ℝ) :
    favorable (tiltedSite v x l) (changeFactor a h p x) := by
  have hx0 : 0 < x := by linarith
  have hx1 := sub_pos.mpr hx'
  refine Or.inr ⟨fun z => by unfold changeFactor; split <;> positivity, ?_⟩
  apply lt_of_eq_of_lt _ hs
  simp [Fintype.sum_prod_type, tiltedSite, bern, changeLog, changeFactor]
  ring

theorem choose_sample {h p v a : ℝ} (hp : 0 < p) (hh : p < h) (hv : v < 1)
    (ha0 : 0 < a) (ha' : a < 2*Real.sqrt (h*p)) :
    ∃ x : ℝ, 1/2 < x ∧ x < 1 ∧
      meanEnd v x (p*(1-v)/h) < 1/2 ∧ changeLog a h p x < 0 := by
  have hh0 := hp.trans hh
  have he : a/2 < Real.sqrt (h*p) := by linarith
  have hq := (Real.lt_sqrt (by positivity)).mp he
  have h0 : changeLog a h p (1/2) < 0 := by
    have h1 : (a*(1/2)/p)*(a*(1/2)/h) < 1 := by
      rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      nlinarith
    have ht := Real.log_neg (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity)] at ht
    unfold changeLog
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    linarith
  have hy : meanEnd v (1/2) (p*(1-v)/h) < 1/2 := by
    have hl : p*(1-v)/h < 1-v := (div_lt_iff₀ hh0).mpr (by nlinarith)
    unfold meanEnd; linarith
  have hc : ContinuousAt (changeLog a h p) (1/2) := by
    unfold changeLog
    have h1 : ContinuousAt (fun x : ℝ => Real.log (a*x/p)) (1/2) :=
      (continuousAt_const.mul continuousAt_id |>.div_const p).log (by norm_num; simp [ha0.ne', hp.ne'])
    have h2 : ContinuousAt (fun x : ℝ => Real.log (a*(1-x)/h)) (1/2) :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id) |>.div_const h).log
        (by norm_num; simp [ha0.ne', hh0.ne'])
    exact (continuousAt_id.mul h1).add ((continuousAt_const.sub continuousAt_id).mul h2)
  have hd : ContinuousAt (fun x => meanEnd v x (p*(1-v)/h)) (1/2) :=
    (continuousAt_id.mul continuousAt_const).add
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
  have hu : ∀ᶠ x in 𝓝[>] (1/2:ℝ), 1/2 < x := self_mem_nhdsWithin
  have hv : ∀ᶠ x in 𝓝[>] (1/2:ℝ), x < 1 := mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num))
  obtain ⟨x,hx,hx',hy',hs⟩ := (hu.and (hv.and
    (((tendsto_nhdsWithin_of_tendsto_nhds hd).eventually_lt_const hy).and
    ((tendsto_nhdsWithin_of_tendsto_nhds hc).eventually_lt_const h0)))).exists
  exact ⟨x,hx,hx',hy',hs⟩


theorem site_change (hk : 0 < K) {h p : ℝ} (hp : 0 < p) (hh : p < h)
    (v a x : ℝ) (z : Boundary) :
    changeFactor a h p x z * renewal K h p v (boundaryWord K z) =
      a * tiltedSite v x (p*(1-v)/h) z := by
  have hh0 := hp.trans hh
  rcases z with ⟨_ | _,_ | _⟩ <;>
    simp [changeFactor,renewal,site,single,boundaryWord,flat_ne hk,tiltedSite,bern] <;>
    field_simp

theorem ideal_lower (hk : 0 < K) {h p v a : ℝ} (hp : 0 < p) (hh : p < h)
    (hv : 0 < v) (hv' : v < 1) (ha : 0 < a) (ha' : a < 2*Real.sqrt (h*p)) :
    ∀ᶠ n : ℕ in atTop, 1/2 * a^(n+1) ≤ deploy (renewal K h p v) (markov K h p) 0 n := by
  obtain ⟨x,hx,hx',hy,hs⟩ := choose_sample hp hh hv' ha ha'
  have hh0 := hp.trans hh
  let l := p*(1-v)/h
  let ν := tiltedSite v x l
  let F := changeFactor a h p x
  let P := renewal K h p v
  let Q := markov K h p
  have hP : ∀ z, 0 ≤ P z := renew_nn hp hh hv hv'
  have hQ : ∀ z, 0 ≤ Q z := markov_nn hp hh
  have hc := competitor_pos hk hp hh
  have hl : l < 1 := (div_lt_one hh0).mpr (by nlinarith)
  have hl' : 0 < l := div_pos (mul_pos hp (sub_pos.mpr hv')) hh0
  have hn : ∑ z, ν z = 1 := tiltedSite_one _ _ _
  have hν : ∀ z, 0 < ν z := tiltedSite_pos hv hv' hx hx' hl' hl
  have hR : ∀ z u, 0 ≤ markovRatio K h p z u := fun z u => div_nonneg (hQ _) (hc z).le
  have hr : ∀ u, favorable ν (fun z => markovRatio K h p z u) := by
    intro u
    rcases classify_even hk hp hh u with he | he | ⟨z,hz⟩
    · rw [he]; exact (general_signs hp hh hx hy).1
    · rw [he]; exact (general_signs hp hh hx hy).2
    · exact Or.inl ⟨z,hν z,hz⟩
  have hF (z) : 0 ≤ F z := by
    have hx0 : 0 < x := by linarith
    have hx1 := sub_pos.mpr hx'
    unfold F changeFactor; split <;> positivity
  obtain ⟨t,m,ht,ht',hm,hm',h1⟩ := common_tilt (fun z => (hν z).le) hn hR hr
  obtain ⟨s,r,hs',_,hr0,hr',h2⟩ := common_tilt (I := Unit) (R := fun z _ => F z)
    (fun z => (hν z).le) hn (fun z _ => hF z)
    (fun _ => tilted_change_sign ha hp hh0 hx hx' hs l)
  have ht0 := moment_decay (K := K) (t := t) hm (le_refl (0:ℝ)) hr0 hr'
    (by simpa [Real.zero_rpow ht.ne'] using hm')
  filter_upwards [ht0.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n he
  let loss := fun z : Fin (n+1) → Boundary => wordLoss P Q 0 (boundaryWord K ∘ z)
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have wins (z : Fin (n+1) → Boundary)
      (hg : classRatio (markovRatio K h p) (increments K n).symm 0 z < 1)
      (hf : (∏ i, F (z i)) < 1) : a^(n+1)*iidMass ν z ≤ loss z := by
    have hw := class_forces_error (boundaryWord K) Q hQ (flat K true) hc
      (le_refl (0:ℝ)) zero_lt_one z (by simpa [markovRatio] using hg)
    unfold loss wordLoss
    rw [if_neg hw,sub_zero,one_pow,one_mul]
    have he' : (∏ i, F (z i))*iidMass P (boundaryWord K ∘ z) = a^(n+1)*iidMass ν z := by
      unfold iidMass
      rw [← Finset.prod_mul_distrib]
      have he'' (i) : F (z i)*P ((boundaryWord K ∘ z) i) = a*ν (z i) :=
        site_change hk hp hh v a x (z i)
      simp_rw [he'']
      simp [Finset.prod_mul_distrib]
    rw [← he']
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => hP _) hf.le
  have hh' := clean_loss (fun z => (hν z).le) hn hR ht ht'.le (le_refl (0:ℝ))
    h1 (increments K n).symm hF hs' (h2 ()) (loss := loss) (fun _ => wordLoss_nn hP Q h0.2 _)
    (pow_nonneg ha.le (n+1)) wins
  rw [mul_comm]
  apply le_trans _ (hh'.trans (restrict_words hP Q h0 n _ (boundary_injective hk)))
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ha.le _)

/-- The Markov root under the true law. The proof bounds a likelihood
moment for each odd shift above, and tilts boundary histories below. -/
theorem markov_root (hk : 2 ≤ K) {h p v : ℝ} (hp : 0 < p) (hh : 2*p < h)
    (hv : 0 < v) (hv' : v < 1) :
    Tendsto (fun n : ℕ => (deploy (renewal K h p v) (markov K h p) 0 n)^(((n+1:ℕ):ℝ)⁻¹))
      atTop (𝓝 (2*Real.sqrt (h*p))) := by
  have hk' : 0 < K := by omega
  have hh' : p < h := by linarith
  have hh0 := hp.trans hh'
  let D (d : ℕ) := deploy (renewal K h p v) (markov K h p) 0 (d-1)
  obtain ⟨C,hC⟩ := markov_upper hk' hp hh hv hv'
  have ht : Tendsto (fun d : ℕ => (D d)^((d:ℝ)⁻¹)) atTop (𝓝 (2*Real.sqrt (h*p))) := by
    refine sandwich_root (C := C) (by positivity) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      simpa only [Nat.sub_add_cancel hd,D] using hC (d-1)
    · intro a ha ha'
      refine ⟨1/2,by norm_num,?_⟩
      have hl := (tendsto_sub_atTop_nat 1).eventually (ideal_lower hk' hp hh' hv hv' ha ha')
      filter_upwards [hl,eventually_ge_atTop 1] with d h1 hd
      simpa only [Nat.sub_add_cancel hd,D] using h1
  simpa only [Function.comp_def,D,Nat.add_sub_cancel] using ht.comp (tendsto_add_atTop_nat 1)

theorem exact_B_log_ratio (hk : 2 ≤ K) {p : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+2)) :
    let h := 1-K*p
    let B := renewal K h p (3/4)
    Tendsto (fun n : ℕ => Real.log (deploy B (markov K h p) 0 n / oracle B 0 n) /
      ((n+1:ℕ):ℝ)) atTop (𝓝 (Real.log (h/(h-p/4))/2)) := by
  let h := 1-K*p
  let B := renewal K h p (3/4)
  have hh : 2*p < h := by
    have := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+2)).mp hr
    unfold h; nlinarith
  have hh' : p < h := by linarith
  have hb : ∀ z, 0 ≤ B z := renew_nn hp hh' (by norm_num) (by norm_num)
  have ht := ideal_oracle_root (v := 3/4) hk hp hh' (by norm_num) (by norm_num)
  refine lawB_log_ratio (d := fun n => n+1) hp hh' ?_
    (markov_root hk hp hh (by norm_num) (by norm_num)) ?_
  · obtain ⟨_,u,hu⟩ := affinity_max (b := p*(1-3/4)) hk
      (show 0 ≤ h-p*(1-3/4) by linarith) (show 0 ≤ p*(3/4) by linarith) hp.le (by linarith)
    have hu' : 0 < oddAffinity B B u := by
      apply lt_of_lt_of_eq _ hu.symm
      have : 0 < h-p*(1-3/4) := by linarith
      apply lt_of_lt_of_le _ (le_max_left _ _)
      positivity
    refine Eventually.of_forall fun n => ?_
    have ho := oracle_positive hb hu' ⟨le_refl (0:ℝ),zero_le_one⟩ n
    exact ⟨ho.trans_le (bayesRisk_le_risk _ _),ho⟩
  · rw [show p*(1-3/4) = p/4 by ring,show p*(3/4) = 3*p/4 by ring] at ht
    exact ht

end
end RenewalQEC.Distance
