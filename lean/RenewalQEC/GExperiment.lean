import RenewalQEC.GProbe

/-! # G.3. Comparing finite calibration experiments by deterministic observation -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Finset Real Filter Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {K m : ℕ} {p : ℝ}
  {A : ℝ → X → ℝ} {B : ℝ → Y → ℝ} {V : Set ℝ}

/-- Equality of finite expectations after observing a statistic. -/
def Observes (A : ℝ → X → ℝ) (B : ℝ → Y → ℝ) (f : X → Y) :=
  ∀ v : ℝ, ∀ g : Y → ℝ, ∑ x, A v x*g (f x) = ∑ y, B v y*g y

theorem Observes.trans {C : ℝ → Z → ℝ} {f : X → Y} {g : Y → Z}
    (hf : Observes A B f) (hg : Observes B C g) : Observes A C (g ∘ f) :=
  fun v h => (hf v (h ∘ g)).trans (hg v h)

theorem Observes.sample {f : X → Y} (hf : Observes A B f) (n : ℕ) :
    Observes (samples A n) (samples B n) (fun x => f ∘ x) := by
  induction n with
  | zero =>
    intro v h
    simp [samples,iidMass]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro v h
    rw [← (Fin.consEquiv (n := n) (fun _ => X)).sum_comp,
      ← (Fin.consEquiv (n := n) (fun _ => Y)).sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
    have he (x : X) (z : Fin n → X) :
        f ∘ Fin.cons x z = (Fin.cons (f x) (f ∘ z) : Fin (n+1) → Y) := by
      funext i; cases i using Fin.cases <;> simp
    change (∑ x, ∑ z : Fin n → X, iidMass (A v) (Fin.cons x z)*h (f ∘ Fin.cons x z)) =
      ∑ y, ∑ z : Fin n → Y, iidMass (B v) (Fin.cons y z)*h (Fin.cons y z)
    simp only [he,iidMass,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc,← mul_sum]
    refine Eq.trans ?_ (hf v (fun y => ∑ z : Fin n → Y, iidMass (B v) z*h (Fin.cons y z)))
    exact sum_congr rfl fun x _ => congrArg (A v x * ·) (ih v (fun z => h (Fin.cons (f x) z)))

theorem Model.data_processing (G : Model K p) (hV : V ⊆ Set.Ico 0 1) (hne : V.Nonempty)
    (ha : Sampling A V) {f : X → Y} (hf : Observes A B f) (m : ℕ) :
    cost K m p V A ≤ cost K m p V B := by
  letI : Nonempty (Y → Rule K m) := ⟨fun _ => design K m p 0⟩
  refine le_ciInf fun δ => ?_
  have he : paid p A (δ ∘ f) = paid p B δ := funext fun v => hf v (fun y => excess p (δ y) v)
  exact (G.cost_bounds hV hne ha _).2.trans_eq (by rw [he])

def observed [DecidableEq Y] (A : ℝ → X → ℝ) (f : X → Y) (v : ℝ) (y : Y) :=
  ∑ x, if f x = y then A v x else 0

theorem observes_map [DecidableEq Y] (A : ℝ → X → ℝ) (f : X → Y) :
    Observes A (observed A f) f := by
  intro v g
  simp only [observed,sum_mul]
  rw [sum_comm (s := (univ : Finset Y))]
  exact sum_congr rfl fun x _ => by simp

theorem Sampling.map [DecidableEq Y] (ha : Sampling A V) (f : X → Y) :
    Sampling (observed A f) V := by
  intro v hv
  refine ⟨fun y => sum_nonneg fun x _ => ite_nonneg ((ha v hv).1 x) le_rfl,?_⟩
  simpa using ((observes_map A f v (fun _ => 1)).symm.trans
    (by simp [(ha v hv).2] : (∑ x, A v x*(1:ℝ)) = 1))

theorem Model.source_sampling (G : Model K p) (hV : V ⊆ Set.Ioo 0 1) :
    Sampling (source K p) V :=
  fun v hv => ⟨G.nn ⟨(hV hv).1.le,(hV hv).2⟩,source_one (by have := G.hk; omega) p v⟩

theorem Model.source_regular (G : Model K p) (hV : V ⊆ Set.Ioo 0 1) (hc : IsCompact V)
    (hne : V.Nonempty) : Regular (source K p) V := by
  obtain ⟨a,ha,hl⟩ := hc.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b,hb,hu⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  let e := min (p*a) (p*(1-b))
  have hp := G.hp
  have he : 0 < e := lt_min (mul_pos hp (hV ha).1) (mul_pos hp (sub_pos.mpr (hV hb).2))
  refine regular_of_bounds (G.source_sampling hV) (one_div_pos.mpr he) ?_
  intro v hv w hw i
  have hv' := hV hv
  have hw' := hV hw
  have h1 : e ≤ p*v := (min_le_left _ _).trans
    (mul_le_mul_of_nonneg_left (show a ≤ v from hl hv) hp.le)
  have h2 : e ≤ p*(1-v) := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (show v ≤ b from hu hv) 1) hp.le)
  have h3 : e ≤ quietMass K p v := by nlinarith [G.quiet hv'.1.le,hv'.2]
  have hd : |p*(v-w)| ≤ |v-w| := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [G.small])
  have h4 : |p*(1-v)-p*(1-w)| ≤ |v-w| := by
    rw [show p*(1-v)-p*(1-w)=-(p*(v-w)) by ring,abs_neg]; exact hd
  have h5 : |quietMass K p v-quietMass K p w| ≤ |v-w| := by
    rw [show quietMass K p v-quietMass K p w=p*(v-w) by unfold quietMass; ring]; exact hd
  have h6 : |p*v-p*w| ≤ |v-w| := by rw [← mul_sub]; exact hd
  have h7 := (G.source_sampling hV w hw).1 i
  classical
  simp only [source,renewal,site,single] at h7 ⊢
  split_ifs at h7 ⊢ <;> first | exact root_change he h1 h7 h6 | exact root_change he h2 h7 h4 |
    exact root_change he h3 h7 h5 | simp only [sub_self,zero_pow (by decide : 2 ≠ 0)]; positivity

end
end RenewalQEC.Distance.Interval
