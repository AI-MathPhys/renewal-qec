import RenewalQEC.DistanceGap
import RenewalQEC.DistanceExponents

/-! # F.4. Law B on the four boundary words

The sampling law and the change-of-measure test are explicit. Interior
shifts need only a single forbidden boundary word of positive mass.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

abbrev Boundary := Bool × Bool

def sample (x l : ℝ) (z : Boundary) := bern x z.1 * bern (if z.1 then 3/4 else l) z.2
def lastMean (x l : ℝ) := x*(3/4)+(1-x)*l
def zeroShift (h p : ℝ) (z : Boundary) := if z.1 then p/h else h/p
def bothShift (h p : ℝ) (z : Boundary) := if z.2 then h/p else p/h
def changeFactor (a h p x : ℝ) (z : Boundary) :=
  if z.1 then a*x/p else a*(1-x)/h
def changeLog (a h p x : ℝ) :=
  x*Real.log (a*x/p) + (1-x)*Real.log (a*(1-x)/h)

theorem sample_one (x l : ℝ) : ∑ z, sample x l z = 1 := by
  simp [Fintype.sum_prod_type, sample, bern]
  ring

theorem sample_pos {x l : ℝ} (hx : 1/2 < x) (hx' : x < 1) (hl : 0 < l) (hl' : l < 1)
    (z : Boundary) : 0 < sample x l z := by
  have hx0 : 0 < x := by linarith
  have hx1 := sub_pos.mpr hx'
  have hl1 := sub_pos.mpr hl'
  rcases z with ⟨_ | _, _ | _⟩ <;> simp [sample, bern] <;> positivity

theorem endpoint_signs {x l h p : ℝ} (hp : 0 < p) (hh : p < h)
    (hx : 1/2 < x) (hy : lastMean x l < 1/2) :
    favorable (sample x l) (zeroShift h p) ∧ favorable (sample x l) (bothShift h p) := by
  have hh0 := hp.trans hh
  have hlog := Real.log_pos ((one_lt_div hp).mpr hh)
  have he : Real.log (p/h) = -Real.log (h/p) := by rw [← Real.log_inv, inv_div]
  constructor
  · refine Or.inr ⟨fun z => by unfold zeroShift; split <;> positivity, ?_⟩
    apply lt_of_eq_of_lt _ (mul_neg_of_neg_of_pos (show 1-2*x < 0 by linarith) hlog)
    simp [Fintype.sum_prod_type, sample, bern, zeroShift, he]
    ring
  · refine Or.inr ⟨fun z => by unfold bothShift; split <;> positivity, ?_⟩
    apply lt_of_eq_of_lt _ (mul_neg_of_neg_of_pos (show 2*lastMean x l-1 < 0 by linarith) hlog)
    simp [Fintype.sum_prod_type, sample, bern, bothShift, lastMean, he]
    ring

theorem change_sign {a h p x : ℝ} (ha : 0 < a) (hp : 0 < p) (hh : 0 < h)
    (hx : 1/2 < x) (hx' : x < 1) (hs : changeLog a h p x < 0) (l : ℝ) :
    favorable (sample x l) (changeFactor a h p x) := by
  have hx0 : 0 < x := by linarith
  have hx1 := sub_pos.mpr hx'
  refine Or.inr ⟨fun z => by unfold changeFactor; split <;> positivity, ?_⟩
  apply lt_of_eq_of_lt _ hs
  simp [Fintype.sum_prod_type, sample, bern, changeLog, changeFactor]
  ring

/-- Choose a strictly intermediate probability base and a tilt just
above one half. This uses the strict gap for law B at every h > p > 0. -/
theorem boundary_choice {h p : ℝ} (hp : 0 < p) (hh : p < h) :
    ∃ a x : ℝ, 2*Real.sqrt ((h-p/4)*p) < a ∧ 1/2 < x ∧ x < 1 ∧
      lastMean x (p/4/h) < 1/2 ∧ changeLog a h p x < 0 := by
  have hh0 := hp.trans hh
  have hlo : 0 < h-p/4 := by linarith
  have hg : 2*Real.sqrt ((h-p/4)*p) < 2*Real.sqrt (h*p) :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
      (mul_lt_mul_of_pos_right (by linarith) hp)) (by norm_num)
  obtain ⟨a,ha,ha'⟩ := exists_between hg
  have ha0 := lt_trans (by positivity) ha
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
  have hy : lastMean (1/2) (p/4/h) < 1/2 := by
    have hl : p/4/h < 1/4 := (div_lt_iff₀ hh0).mpr (by linarith)
    unfold lastMean; linarith
  have hc : ContinuousAt (changeLog a h p) (1/2) := by
    unfold changeLog
    have h1 : ContinuousAt (fun x : ℝ => Real.log (a*x/p)) (1/2) :=
      (continuousAt_const.mul continuousAt_id |>.div_const p).log (by norm_num; simp [ha0.ne', hp.ne'])
    have h2 : ContinuousAt (fun x : ℝ => Real.log (a*(1-x)/h)) (1/2) :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id) |>.div_const h).log
        (by norm_num; simp [ha0.ne', hh0.ne'])
    exact (continuousAt_id.mul h1).add ((continuousAt_const.sub continuousAt_id).mul h2)
  have hd : ContinuousAt (fun x => lastMean x (p/4/h)) (1/2) :=
    (continuousAt_id.mul continuousAt_const).add
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
  have hu : ∀ᶠ x in 𝓝[>] (1/2:ℝ), 1/2 < x := self_mem_nhdsWithin
  have hv : ∀ᶠ x in 𝓝[>] (1/2:ℝ), x < 1 := mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num))
  obtain ⟨x,hx,hx',hy',hs⟩ := (hu.and (hv.and
    (((tendsto_nhdsWithin_of_tendsto_nhds hd).eventually_lt_const hy).and
    ((tendsto_nhdsWithin_of_tendsto_nhds hc).eventually_lt_const h0)))).exists
  exact ⟨a,x,ha,hx,hx',hy',hs⟩

def boundaryMass (h p : ℝ) (z : Boundary) :=
  (if z.1 then p else h) * bern (if z.1 then 3/4 else p/4/h) z.2

theorem sample_change {a h p x : ℝ} (hp : 0 < p) (hh : 0 < h) (z : Boundary) :
    changeFactor a h p x z * boundaryMass h p z = a * sample x (p/4/h) z := by
  rcases z with ⟨_ | _, y⟩ <;>
    simp [changeFactor, boundaryMass, sample, bern] <;> field_simp

theorem clean_mass {a h p x q : ℝ} {K n : ℕ} (hp : 0 < p) (hh : p < h)
    (hq : q < 1/2) (z : Fin (n+1) → Boundary) (hz : (∏ i, changeFactor a h p x (z i)) < 1) :
    a*(cleanRate K a q)^n * iidMass (sample x (p/4/h)) z ≤
      (1-q)^(K*n) * iidMass (boundaryMass h p) z := by
  have hh0 := hp.trans hh
  have hl : p/4/h < 1 := (div_lt_iff₀ hh0).mpr (by linarith)
  have h0 : 0 ≤ iidMass (boundaryMass h p) z := by
    apply Finset.prod_nonneg
    intro i _
    have h1 := sub_nonneg.mpr hl.le
    cases he : z i with
    | mk b c => cases b <;> cases c <;> simp [boundaryMass, bern] <;> positivity
  have he : (∏ i, changeFactor a h p x (z i)) * iidMass (boundaryMass h p) z =
      a^(n+1) * iidMass (sample x (p/4/h)) z := by
    unfold iidMass
    rw [← Finset.prod_mul_distrib]
    simp_rw [sample_change hp hh0]
    simp [Finset.prod_mul_distrib]
  calc
    _ = (1-q)^(K*n) * (a^(n+1) * iidMass (sample x (p/4/h)) z) := by
      rw [cleanRate, pow_mul, mul_pow, pow_succ]; ring
    _ ≤ _ := by
      rw [← he]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h0 hz.le)
        (pow_nonneg (by linarith) _)

/-- S12 under finite history reductions. The premises no longer refer to
any limits, tilt parameters, fractional moments or asymptotic risk ratios. -/
theorem lawB_noisy_gap {h p : ℝ} (hp : 0 < p) (hh : p < h)
    {K : ℕ} {R : Boundary → Mask K → ℝ} (hR : ∀ z i, 0 ≤ R z i)
    (shifts : ∀ i, (fun z => R z i) = zeroShift h p ∨
      (fun z => R z i) = bothShift h p ∨ ∃ z, R z i = 0)
    (u : ∀ n, PathData K n → Fin (n+1) → Mask K)
    (M O : ℝ → ℕ → ℝ) (loss : ℝ → ∀ n, (Fin (n+1) → Boundary) → ℝ)
    (model : ∀ q : ℝ, 0 ≤ q → q < 1/2 →
      (∃ C : ℝ, ∀ n, 0 < O q n ∧ O q n ≤ C*(oracleRate K (2*Real.sqrt ((h-p/4)*p)) q)^n) ∧
      ∀ n, (∑ z, loss q n z) ≤ M q n ∧ (∀ z, 0 ≤ loss q n z) ∧
        ∀ z, classRatio R (u n) (q/(1-q)) z < 1 →
          (1-q)^(K*n) * iidMass (boundaryMass h p) z ≤ loss q n z) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 ≤ q → q < q₀ → PositiveGap (M q) (O q) := by
  obtain ⟨a,x,ha,hx,hx',hy,hs⟩ := boundary_choice hp hh
  have hh0 := hp.trans hh
  have hp' : 0 < h-p/4 := by linarith
  have hH : 0 < 2*Real.sqrt ((h-p/4)*p) := by positivity
  have ha0 := hH.trans ha
  have hv := sample_pos hx hx' (by positivity : 0 < p/4/h)
    ((div_lt_iff₀ hh0).mpr (by linarith))
  have hr : ∀ i, favorable (sample x (p/4/h)) (fun z => R z i) := by
    intro i
    rcases shifts i with he | he | ⟨z,hz⟩
    · rw [he]; exact (endpoint_signs hp hh hx hy).1
    · rw [he]; exact (endpoint_signs hp hh hx hy).2
    · exact Or.inl ⟨z,hv z,hz⟩
  have hf (z) : 0 ≤ changeFactor a h p x z := by
    have hx0 : 0 < x := by linarith
    have hx1 := sub_pos.mpr hx'
    unfold changeFactor; split <;> positivity
  refine tilted_gap (fun z => (hv z).le) (sample_one _ _) hR hr hf
    (change_sign ha0 hp hh0 hx hx' hs _) hH ha u M O loss ?_
  intro q h0 h1
  obtain ⟨⟨C,ho⟩,hl⟩ := model q h0 h1
  refine ⟨⟨C,Eventually.of_forall ho⟩,Eventually.of_forall fun n => ?_⟩
  exact ⟨(hl n).1,(hl n).2.1,fun z hg hz =>
    (clean_mass hp hh h1 z hz).trans ((hl n).2.2 z hg)⟩

end
end RenewalQEC.Distance
