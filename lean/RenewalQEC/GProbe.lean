import RenewalQEC.GEstimator

/-! # G.3. Physical lag-K check probes and their budget threshold -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology
variable {K : ℕ} {p v w : ℝ} {V : Set ℝ}

def probe (p v : ℝ) := (1-(1-4*p*(1-v))^2)/2

theorem probe_law (hk : 0 < K) (p v : ℝ) :
    (∑ z : Block K 2, blockMass (source K p v) 0 z *
      ((1-blockSign hk (fun i => i.1 ^^ i.2) z)/2)) = probe p v := by
  simp only [← mul_div_assoc,mul_sub,mul_one,← sum_div,sum_sub_distrib,
    block_one (source_one hk p v),block_expect]
  simp [Fintype.sum_prod_type,bern,paritySign,probe]
  ring

def probes (p v : ℝ) := bern (probe p v)

theorem Model.small (G : Model K p) : p ≤ 1/17 := by
  linarith [G.room,mul_nonneg (Nat.cast_nonneg (α := ℝ) K) G.hp.le]

theorem Model.probe_range (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    p*(1-v) ≤ probe p v ∧ probe p v ≤ 1/2 := by
  have h : 0 ≤ p*(1-v) := mul_nonneg G.hp.le (sub_nonneg.mpr hv.2.le)
  have hu : p*(1-v) ≤ 1/17 := by nlinarith [G.small,G.hp,hv.1]
  unfold probe
  constructor
  · nlinarith [mul_nonneg h (sub_nonneg.mpr hu)]
  · nlinarith [sq_nonneg (1-4*p*(1-v))]

theorem Model.probe_change (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    p*|v-w| ≤ |probe p v-probe p w| ∧ |probe p v-probe p w| ≤ |v-w| := by
  let a := 4*p*(1-2*p*(1-v)-2*p*(1-w))
  have hp := G.hp
  have hl : p ≤ a := by
    unfold a
    have h : 1/4 ≤ 1-2*p*(1-v)-2*p*(1-w) := by nlinarith [G.small,hv.1,hw.1]
    nlinarith
  have hu : a ≤ 1 := by
    unfold a
    have h : 1-2*p*(1-v)-2*p*(1-w) ≤ 1 := by nlinarith [hv.2,hw.2]
    nlinarith [G.small]
  rw [show probe p v-probe p w = -(a*(v-w)) by unfold a probe; ring,abs_neg,abs_mul,
    abs_of_pos (hp.trans_le hl)]
  exact ⟨mul_le_mul_of_nonneg_right hl (abs_nonneg _),mul_le_of_le_one_left (abs_nonneg _) hu⟩

theorem Model.probe_sampling (G : Model K p) (hV : V ⊆ Set.Ioo 0 1) :
    Sampling (probes p) V := by
  intro v hv
  obtain ⟨h1,h2⟩ := G.probe_range (hV hv)
  have h3 := mul_pos G.hp (sub_pos.mpr (hV hv).2)
  constructor
  · intro i; cases i <;> simp only [probes,bern,Bool.false_eq_true,↓reduceIte] <;> linarith
  · simp [probes,bern]

theorem root_change {a b d e : ℝ} (he : 0 < e) (ha : e ≤ a) (hb : 0 ≤ b)
    (h : |a-b| ≤ |d|) : (√a-√b)^2 ≤ (1/e)*d^2 := by
  have hl := he.le.trans ha
  have ht : e ≤ (√a+√b)^2 := by
    nlinarith [sq_sqrt hl,mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]
  have hh := mul_le_mul_of_nonneg_left ht (sq_nonneg (√a-√b))
  rw [← mul_pow,mul_comm (√a-√b),← sq_sub_sq,sq_sqrt hl,sq_sqrt hb] at hh
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ he]
  exact hh.trans (sq_le_sq.mpr h)

theorem Model.probe_regular (G : Model K p) (hV : V ⊆ Set.Ioo 0 1) (hc : IsCompact V)
    (hne : V.Nonempty) : Regular (probes p) V := by
  obtain ⟨b,hb,hu⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  have he := mul_pos G.hp (sub_pos.mpr (hV hb).2)
  refine regular_of_bounds (G.probe_sampling hV) (one_div_pos.mpr he) ?_
  intro v hv w hw i
  have hh := (G.probe_change (hV hv) (hV hw)).2
  have h1 := (G.probe_range (hV hv))
  apply root_change he _ (((G.probe_sampling hV) w hw).1 i)
  · cases i
    · simp only [probes,bern,Bool.false_eq_true,↓reduceIte,sub_sub_sub_cancel_left]
      rwa [abs_sub_comm]
    · exact hh
  · have h2 : v ≤ b := hu hv
    have h3 := G.hp
    cases i <;> simp only [probes,bern,Bool.false_eq_true,↓reduceIte] <;> nlinarith [h1.1,h1.2]

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem Model.probe_predicts (G : Model K p) (hV : V ⊆ Set.Ioo 0 1) (hc : IsCompact V)
    (hne : V.Nonempty) : Predicts (probes p) V := by
  have hp := G.hp
  refine ⟨2/p,by positivity,?_⟩
  intro N hN
  let y := fun x : Fin N → Bool => (∑ i, bit (x i))/(N:ℝ)
  have h (x) := hc.exists_isMinOn hne
    (show ContinuousOn (fun u => |probe p u-y x|) V by unfold probe; fun_prop)
  choose est he hm using h
  refine ⟨est,he,?_⟩
  intro v hv
  let f := fun i => bit i-probe p v
  obtain ⟨h1,h2⟩ := G.probe_range (hV hv)
  have h3 := mul_pos hp (sub_pos.mpr (hV hv).2)
  refine ⟨f,?_,?_,?_⟩
  · intro i; cases i <;> simp only [f,bit,Bool.false_eq_true,↓reduceIte,abs_le] <;>
      constructor <;> linarith
  · simp [probes,bern,f,bit]; ring
  intro x
  have h4 : |probe p (est x)-y x| ≤ |probe p v-y x| := hm x hv
  have h5 := (G.probe_change (hV hv) (hV (he x))).1
  have h6 : p*|v-est x| ≤ 2*|probe p v-y x| := by
    linarith only [h4,h5,abs_sub_le (probe p v) (y x) (probe p (est x)),
      abs_sub_comm (y x) (probe p (est x))]
  have h7 : |probe p v-y x| = |SuppG.total f x|/N := by
    rw [abs_sub_comm,← abs_of_pos (show (0:ℝ)<N by positivity),← abs_div]
    congr 1
    simp only [SuppG.total,f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,y]
    field_simp
  rw [h7] at h6
  field_simp at h6 ⊢
  linarith

theorem Model.probe_iff (G : Model K p) (hV : V ⊆ Set.Ioo 0 1)
    (hc : IsCompact V) (ho : Set.OrdConnected V) (hn : ∃ a ∈ V, ∃ b ∈ V, a < b)
    (h : sInf V < cutoff K p) (N : ℕ → ℕ) :
    Tendsto (fun m => cost K m p V (samples (probes p) (N m))) atTop (𝓝 0) ↔
    Tendsto (fun m => (N m:ℝ)/widthD m) atTop atTop := by
  have hne : V.Nonempty := by obtain ⟨v,hv,_⟩ := hn; exact ⟨v,hv⟩
  exact ⟨G.budget_necessary (hV.trans Set.Ioo_subset_Ico_self) ho hn h
    (G.probe_sampling hV) (G.probe_regular hV hc hne) N,
    G.budget_sufficient hV hc hne (G.probe_sampling hV) (G.probe_predicts hV hc hne) N⟩

end
end RenewalQEC.Distance.Interval
