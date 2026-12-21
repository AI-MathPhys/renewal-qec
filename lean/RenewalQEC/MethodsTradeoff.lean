import RenewalQEC.MethodsCrossing

/-! # F.5. Reduction of the two-law problem to strict disagreements

No sign convention is assumed for either oracle. On a tie we can always
obey the other oracle. Both normalizations use the complete table.
-/
namespace RenewalQEC.Methods
noncomputable section
open Distance
namespace AuditF

variable {Y : Type*} [Fintype Y]

abbrev Table (Y : Type*) := Y → Bool → ℝ

def disagree (A B : Table Y) (i : Y) :=
  (A i false < A i true ∧ B i true < B i false) ∨
  (A i true < A i false ∧ B i false < B i true)

open Classical
def conflicts (A B : Table Y) := Finset.univ.filter (disagree A B)

def gap (A : Table Y) (i : Y) := |A i true - A i false| / bayesRisk A

def policy (A B : Table Y) (t : Y → ℝ) (i : Y) : ℝ :=
  if A i false < A i true then (if B i true < B i false then 1-t i else 1)
  else if B i false < B i true then (if A i true < A i false then t i else 1) else 0

def orient (A : Table Y) (w : Y → ℝ) (i : Y) :=
  if A i false < A i true then 1-w i else w i

theorem gap_pos {A B : Table Y} (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B) :
    ∀ i ∈ conflicts A B, 0 < gap A i ∧ 0 < gap B i := by
  intro i hi
  rcases (Finset.mem_filter.mp hi).2 with ⟨h,k⟩|⟨h,k⟩ <;>
    exact ⟨div_pos (abs_pos.mpr (by linarith)) ha,div_pos (abs_pos.mpr (by linarith)) hb⟩

theorem valid {A B : Table Y} {t : Y → ℝ}
    (h : ∀ i ∈ conflicts A B, t i ∈ Set.Icc (0:ℝ) 1) :
    ∀ i, policy A B t i ∈ Set.Icc (0:ℝ) 1 := by
  intro i
  unfold policy
  split_ifs with h₁ h₂ h₃ h₄
  · obtain ⟨hl,hr⟩ := h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨h₁,h₂⟩⟩)
    constructor <;> linarith
  · exact ⟨zero_le_one,le_rfl⟩
  · exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨h₄,h₃⟩⟩)
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_rfl,zero_le_one⟩

omit [Fintype Y] in
theorem outside (A B : Table Y) (t : Y → ℝ) (i : Y) (h : ¬ disagree A B i) :
    LP.loss A (policy A B t) i = 0 ∧ LP.loss B (policy A B t) i = 0 := by
  unfold disagree at h
  unfold LP.loss policy
  split_ifs with h₁ h₂ h₃ h₄
  · exact (h (Or.inl ⟨h₁,h₂⟩)).elim
  · rw [max_eq_right h₁.le,max_eq_right (le_of_not_gt h₂)]
    constructor <;> ring
  · exact (h (Or.inr ⟨h₄,h₃⟩)).elim
  · rw [max_eq_right (le_of_not_gt h₄),max_eq_right h₃.le]
    constructor <;> ring
  · rw [max_eq_left (le_of_not_gt h₁),max_eq_left (le_of_not_gt h₃)]
    constructor <;> ring

theorem inside (A B : Table Y) (w : Y → ℝ) (i : Y) (h : i ∈ conflicts A B) :
    LP.loss A w i / bayesRisk A = gap A i * orient A w i ∧
    LP.loss B w i / bayesRisk B = gap B i * (1 - orient A w i) := by
  rcases (Finset.mem_filter.mp h).2 with ⟨ha,hb⟩|⟨ha,hb⟩
  · unfold LP.loss gap orient
    rw [if_pos ha,max_eq_right ha.le,max_eq_left hb.le,
      abs_of_nonneg (sub_nonneg.mpr ha.le),abs_of_nonpos (sub_nonpos.mpr hb.le)]
    constructor <;> ring
  · unfold LP.loss gap orient
    rw [if_neg ha.not_gt,max_eq_left ha.le,max_eq_right hb.le,
      abs_of_nonpos (sub_nonpos.mpr ha.le),abs_of_nonneg (sub_nonneg.mpr hb.le)]
    constructor <;> ring

def score (A B : Table Y) (t : Y → ℝ) :=
  max (left (conflicts A B) (gap A) t) (right (conflicts A B) (gap B) t)

theorem realized (A B : Table Y) (t : Y → ℝ) (h : ∀ i ∈ conflicts A B, t i ∈ Set.Icc (0:ℝ) 1) :
    relative A B (LP.coin _ (valid h)) = score A B t := by
  have he (W : Table Y) (ho : ∀ i, ¬ disagree A B i → LP.loss W (policy A B t) i = 0) :
      (risk W (LP.coin _ (valid h)) - bayesRisk W) / bayesRisk W =
        ∑ i ∈ conflicts A B, LP.loss W (policy A B t) i / bayesRisk W := by
    rw [LP.total,Finset.sum_div]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hn
    rw [ho i (fun e => hn (Finset.mem_filter.mpr ⟨hi,e⟩)),zero_div]
  have ht (i) (hi : i ∈ conflicts A B) : orient A (policy A B t) i = t i := by
    rcases (Finset.mem_filter.mp hi).2 with ⟨ha,hb⟩|⟨ha,hb⟩
    · simp [orient,policy,ha,hb]
    · simp [orient,policy,ha,hb,ha.not_gt]
  rw [relative,he A (fun i hi => (outside A B t i hi).1),
    he B (fun i hi => (outside A B t i hi).2),score]
  exact congrArg₂ max (Finset.sum_congr rfl fun i hi => by rw [(inside A B _ i hi).1,ht i hi])
    (Finset.sum_congr rfl fun i hi => by rw [(inside A B _ i hi).2,ht i hi])

theorem lower {A B : Table Y} (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    (δ : RandomizedDecoder Y Bool) :
    score A B (orient A fun i => δ.prob i true) ≤ relative A B δ := by
  let w := fun i => δ.prob i true
  have he (W : Table Y) (hw : 0 < bayesRisk W) :
      ∑ i ∈ conflicts A B, LP.loss W w i / bayesRisk W ≤
        (risk W δ - bayesRisk W) / bayesRisk W := by
    rw [LP.total,Finset.sum_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    have h := recordExcessRisk_nonneg W δ i
    rw [LP.binary_loss] at h
    exact div_nonneg h hw.le
  apply max_le_max
  · apply le_trans _ (he A ha)
    exact le_of_eq (Finset.sum_congr rfl fun i hi => (inside A B w i hi).1.symm)
  · apply le_trans _ (he B hb)
    exact le_of_eq (Finset.sum_congr rfl fun i hi => (inside A B w i hi).2.symm)

/-- A sorted balanced tradeoff attains the optimum over *all* rules. -/
theorem sorted_optimal {A B : Table Y} (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    {k : Y} {t : Y → ℝ} (ht : Plan (conflicts A B) (gap A) (gap B) 0 0 k t) :
    relative A B (LP.coin _ (valid ht.prob)) = minimax A B ∧
    minimax A B = left (conflicts A B) (gap A) t := by
  have h := ht.balance
  simp only [zero_add] at h
  have hv := realized A B t ht.prob
  rw [score,← h,max_self] at hv
  obtain ⟨δ,hδ⟩ := minimax_attained A B
  have hlow : left (conflicts A B) (gap A) t ≤ minimax A B := by
    rw [← hδ]
    apply le_trans _ (lower ha hb δ)
    apply best (gap_pos ha hb) ht
    intro i _
    obtain ⟨h₁,h₂⟩ := LP.bounds δ i
    unfold orient
    split <;> constructor <;> linarith
  have he := le_antisymm ((minimax_le A B _ ha.le).2.trans hv.le) hlow
  exact ⟨hv.trans he.symm,he⟩

theorem sorted_exists {A B : Table Y} (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    (hne : (conflicts A B).Nonempty) :
    ∃ k t, Plan (conflicts A B) (gap A) (gap B) 0 0 k t ∧
      minimax A B = left (conflicts A B) (gap A) t := by
  have h := gap_pos ha hb
  obtain ⟨k,t,ht⟩ := sorted_plan (conflicts A B) (gap A) (gap B) h 0 0
    (by rw [zero_add]; exact Finset.sum_pos (fun i hi => (h i hi).2) hne)
    (by rw [zero_add]; exact (Finset.sum_pos (fun i hi => (h i hi).1) hne).le)
  exact ⟨k,t,ht,(sorted_optimal ha hb ht).2⟩

theorem no_conflict {A B : Table Y} (ha : 0 < bayesRisk A)
    (h : conflicts A B = ∅) : minimax A B = 0 := by
  have he := realized A B (fun _ => 0) (fun _ _ => ⟨le_rfl,zero_le_one⟩)
  simp only [score,h,left,right,Finset.sum_empty,max_self] at he
  obtain ⟨hn,hb⟩ := minimax_le A B (LP.coin _ (valid (A := A) (B := B) (t := fun _ => 0)
    (fun _ _ => ⟨le_rfl,zero_le_one⟩))) ha.le
  exact le_antisymm (hb.trans he.le) hn

end AuditF
end
end RenewalQEC.Methods
