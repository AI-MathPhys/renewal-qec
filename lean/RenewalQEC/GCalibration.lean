import RenewalQEC.GSubgaussian

/-! # G.3. Independent calibration observations and deployment risk

An observation indexes a randomized rule on the entire deployment record.
This includes joint rules, with no restriction to a plug-in estimate. -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology
variable {K m : ℕ} {p : ℝ} {V : Set ℝ}
variable {X : Type} [Fintype X]

def paid (p : ℝ) (A : ℝ → X → ℝ) (δ : X → Rule K m) (v : ℝ) :=
  ∑ i, A v i * excess p (δ i) v

def cost (K m : ℕ) (p : ℝ) (V : Set ℝ) (A : ℝ → X → ℝ) :=
  ⨅ δ : X → Rule K m, sSup (paid p A δ '' V)

def Sampling (A : ℝ → X → ℝ) (V : Set ℝ) :=
  ∀ v ∈ V, (∀ i, 0 ≤ A v i) ∧ ∑ i, A v i = 1

variable {A : ℝ → X → ℝ}

theorem Model.paid_bounds (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (ha : Sampling A V) (δ : X → Rule K m) {v : ℝ} (hv : v ∈ V) :
    0 ≤ paid p A δ v ∧ paid p A δ v ≤ 1 / (p^(2*m+1)/2) := by
  obtain ⟨hn,ho⟩ := ha v hv
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hn i) (G.bounds (hV hv) _).1,?_⟩
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (G.bounds (hV hv) (δ i)).2
    (hn i)).trans_eq ?_
  rw [← sum_mul,ho,one_mul]

theorem Model.cost_bounds (G : Model K p) (hV : V ⊆ Set.Ico 0 1) (hne : V.Nonempty)
    (ha : Sampling A V) (δ : X → Rule K m) :
    0 ≤ cost K m p V A ∧ cost K m p V A ≤ sSup (paid p A δ '' V) := by
  obtain ⟨v,hv⟩ := hne
  have h (f : X → Rule K m) : 0 ≤ sSup (paid p A f '' V) :=
    (G.paid_bounds hV ha f hv).1.trans (le_csSup
      ⟨_,Set.forall_mem_image.mpr fun _ hw => (G.paid_bounds hV ha f hw).2⟩
      (Set.mem_image_of_mem _ hv))
  letI : Nonempty (X → Rule K m) := ⟨δ⟩
  exact ⟨le_ciInf h,ciInf_le ⟨0,Set.forall_mem_range.mpr h⟩ δ⟩

theorem Model.cost_pair (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (ha : Sampling A V) {v w : ℝ} (hv : v ∈ V) (hw : w ∈ V) (m : ℕ) :
    (∑ i, min (A v i) (A w i))*minimax (table K m p v) (table K m p w) ≤
      2*cost K m p V A := by
  let M := minimax (table K m p v) (table K m p w)
  rw [← div_le_iff₀' (by norm_num : (0:ℝ)<2)]
  letI : Nonempty (X → Rule K m) := ⟨fun _ => design K m p v⟩
  refine le_ciInf fun f => ?_
  have hh (i) : min (A v i) (A w i)*M ≤
      A v i*excess p (f i) v + A w i*excess p (f i) w := by
    have hv' := (G.bounds (hV hv) (f i)).1
    have hw' := (G.bounds (hV hw) (f i)).1
    have hm : M ≤ excess p (f i) v + excess p (f i) w :=
      (minimax_le _ _ (f i) (G.pos (hV hv) m).le).2.trans (max_le
        (le_add_of_nonneg_right hw') (le_add_of_nonneg_left hv'))
    refine (mul_le_mul_of_nonneg_left hm (le_min ((ha v hv).1 i) ((ha w hw).1 i))).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hv')
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hw')
  have hu (u) (h : u ∈ V) : paid p A f u ≤ sSup (paid p A f '' V) :=
    le_csSup ⟨_,Set.forall_mem_image.mpr fun _ hw' => (G.paid_bounds hV ha f hw').2⟩
      (Set.mem_image_of_mem _ h)
  rw [div_le_iff₀ (by norm_num),mul_two,sum_mul]
  exact (sum_le_sum fun i _ => hh i).trans (by rw [sum_add_distrib]; exact add_le_add (hu v hv) (hu w hw))

/-- Repeated calibration with a common distribution is exactly useless. -/
theorem Model.no_information (G : Model K p) (hV : V ⊆ Set.Ico 0 1) (hne : V.Nonempty)
    {q : X → ℝ} (hn : ∀ i, 0 ≤ q i) (ho : ∑ i, q i = 1) (m : ℕ) :
    cost K m p V (fun _ => q) = D K m p V := by
  have ha : Sampling (fun _ => q) V := fun _ _ => ⟨hn,ho⟩
  letI : Nonempty (X → Rule K m) := ⟨fun _ => design K m p 0⟩
  rw [G.paper_penalty hV]
  apply le_antisymm
  · refine le_csInf ⟨_,design K m p 0,rfl⟩ ?_
    rintro _ ⟨δ,rfl⟩
    have he : paid p (fun _ => q) (fun _ => δ) = excess p δ := by
      funext v; rw [paid,← sum_mul,ho,one_mul]
    exact (G.cost_bounds hV hne ha (fun _ => δ)).2.trans_eq (by rw [he]; rfl)
  · refine le_ciInf fun δ => ?_
    let d : Rule K m :=
      { prob := fun y b => ∑ i, q i*(δ i).prob y b
        nonneg := fun y b => sum_nonneg fun i _ => mul_nonneg (hn i) ((δ i).nonneg _ _)
        sum_one := fun y => by
          rw [sum_comm]; simp only [← mul_sum,RandomizedDecoder.sum_one,mul_one,ho] }
    have he : paid p (fun _ => q) δ = excess p d := by
      funext v
      let T := table K m p v
      have hl (y b) : ∑ i, q i*(T y b*(1-(δ i).prob y b)) = T y b*(1-d.prob y b) := by
        simp only [d,mul_left_comm (q _) (T y b),← mul_sum,mul_sub,mul_one,sum_sub_distrib,← sum_mul,ho,one_mul]
      have hh : (∑ i, q i*risk T (δ i)) = risk T d := by
        simp only [risk,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => hl y b
      change (∑ i, q i*((risk T (δ i)-bayesRisk T)/bayesRisk T)) = _
      simp only [← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,← sum_mul,ho,one_mul,hh]
      rfl
    rw [he]
    exact (G.penalty_bounds hV hne d).2

end
end RenewalQEC.Distance.Interval
