import RenewalQEC.MethodsLP

/-! # Supplement F.5. The sorted fractional tradeoff

Amounts are already normalized by their respective oracle risks. A plan
takes records in decreasing order of benefit to cost and randomizes on
at most the crossing record. Ties in the ordering are arbitrary.
-/
namespace RenewalQEC.Methods
noncomputable section
open Distance
namespace AuditF

variable {Y : Type*}

def left (s : Finset Y) (a t : Y → ℝ) := ∑ i ∈ s, a i * t i
def right (s : Finset Y) (b t : Y → ℝ) := ∑ i ∈ s, b i * (1 - t i)

structure Plan (s : Finset Y) (a b : Y → ℝ) (L R : ℝ) (k : Y) (t : Y → ℝ) : Prop where
  mem : k ∈ s
  prob : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1
  first : ∀ i ∈ s, b k / a k < b i / a i → t i = 1
  last : ∀ i ∈ s, b i / a i < b k / a k → t i = 0
  unique : ∀ i ∈ s, i ≠ k → t i = 0 ∨ t i = 1
  balance : L + left s a t = R + right s b t

/-- The value returned by the exact arithmetic implementation at the crossing,
with raw gaps x,y, remaining loss r under B (including the crossing record)
and accumulated loss l under A. -/
theorem crossing_value {x y ra rb l r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < ra) (hb : 0 < rb) (hl : l * rb ≤ r * ra)
    (hr : (r-y)*ra ≤ (l+x)*rb) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (l+x*t)/ra = (r-y*t)/rb ∧
      (l+x*t)/ra = (l*y+r*x)/(ra*y+rb*x) := by
  have hd : 0 < ra*y+rb*x := by positivity
  refine ⟨(r*ra-l*rb)/(ra*y+rb*x), ⟨div_nonneg (by linarith) hd.le,
    (div_le_one hd).mpr (by linarith)⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-- Beginning in the interval bracketing the crossing, repeatedly remove
a maximum ratio, stopping on the first record where the balance switches. -/
theorem sorted_plan (s : Finset Y) (a b : Y → ℝ) (h : ∀ i ∈ s, 0 < a i ∧ 0 < b i)
    (L R : ℝ) (hl : L < R + ∑ i ∈ s, b i) (hr : R ≤ L + ∑ i ∈ s, a i) :
    ∃ k t, Plan s a b L R k t := by
  classical
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    have hs : s.Nonempty := by
      by_contra! hn
      rw [hn,Finset.sum_empty] at hl hr
      linarith
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image s (fun i => b i / a i) hs
    obtain ⟨ha,hb⟩ := h k hk
    let u := s.erase k
    have hu : ∀ i ∈ u, 0 < a i ∧ 0 < b i := fun i hi => h i (Finset.mem_of_mem_erase hi)
    have sa := s.add_sum_erase a hk
    have sb := s.add_sum_erase b hk
    rw [← sa] at hr
    rw [← sb] at hl
    by_cases he : R + (∑ i ∈ u, b i) ≤ L + a k
    · let f := (R + (b k + ∑ i ∈ u, b i) - L) / (a k + b k)
      have hd := add_pos ha hb
      have hf : f ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hl.le) hd.le,(div_le_one hd).mpr (by linarith)⟩
      let t (i : Y) : ℝ := if i = k then f else 0
      have hz (i) (hi : i ∈ u) : t i = 0 := if_neg (Finset.mem_erase.mp hi).1
      refine ⟨k,t,hk,?_,?_,?_,?_,?_⟩
      · intro i _
        unfold t; split; exact hf; exact ⟨le_rfl,zero_le_one⟩
      · intro i hi e; exact ((hmax i hi).not_gt e).elim
      · intro i _ e
        exact if_neg (fun heq => by subst i; exact e.false)
      · intro i _ hi; exact Or.inl (if_neg hi)
      · have ht : t k = f := if_pos rfl
        have h₁ : ∑ i ∈ u, a i*t i = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hz i hi,mul_zero])
        have h₂ : ∑ i ∈ u, b i*(1-t i) = ∑ i ∈ u, b i :=
          Finset.sum_congr rfl (fun i hi => by rw [hz i hi,sub_zero,mul_one])
        unfold left right
        rw [← s.add_sum_erase (fun i => a i*t i) hk,
          ← s.add_sum_erase (fun i => b i*(1-t i)) hk,ht,h₁,h₂]
        have hf' : f * (a k + b k) = _ := div_mul_cancel₀ _ hd.ne'
        linarith
    · obtain ⟨j,w,hw⟩ := ih u (Finset.erase_ssubset hk) hu (L + a k)
        (lt_of_not_ge he) (by rw [add_assoc]; exact hr)
      let t (i : Y) : ℝ := if i = k then 1 else w i
      have ht (i) (hi : i ∈ u) : t i = w i := if_neg (Finset.mem_erase.mp hi).1
      have hk' : t k = 1 := if_pos rfl
      have hj := Finset.mem_of_mem_erase hw.mem
      refine ⟨j,t,hj,?_,?_,?_,?_,?_⟩
      · intro i hi
        by_cases e : i = k
        · rw [e,hk']; exact ⟨zero_le_one,le_rfl⟩
        · rw [show t i = w i from if_neg e]; exact hw.prob i (Finset.mem_erase.mpr ⟨e,hi⟩)
      · intro i hi e
        by_cases ie : i = k
        · rw [ie,hk']
        · exact (if_neg ie : t i = w i).trans (hw.first i (Finset.mem_erase.mpr ⟨ie,hi⟩) e)
      · intro i hi e
        have ie : i ≠ k := fun ie => by subst i; exact (hmax j hj).not_gt e
        exact (if_neg ie : t i = w i).trans (hw.last i (Finset.mem_erase.mpr ⟨ie,hi⟩) e)
      · intro i hi ne
        by_cases ie : i = k
        · exact Or.inr (by rw [ie,hk'])
        · have hi' := Finset.mem_erase.mpr ⟨ie,hi⟩
          rw [ht i hi']; exact hw.unique i hi' ne
      · have h₁ : ∑ i ∈ u, a i*t i = left u a w :=
          Finset.sum_congr rfl (fun i hi => by rw [ht i hi])
        have h₂ : ∑ i ∈ u, b i*(1-t i) = right u b w :=
          Finset.sum_congr rfl (fun i hi => by rw [ht i hi])
        unfold left right
        rw [← s.add_sum_erase (fun i => a i*t i) hk,
          ← s.add_sum_erase (fun i => b i*(1-t i)) hk,hk',h₁,h₂]
        linarith [hw.balance]

/-- A nonnegative supporting price at the crossing gives a certificate
for every randomized competitor, even with tied ratios. -/
theorem best {s : Finset Y} {a b t : Y → ℝ} {k : Y}
    (h : ∀ i ∈ s, 0 < a i ∧ 0 < b i) (ht : Plan s a b 0 0 k t)
    (w : Y → ℝ) (hw : ∀ i ∈ s, w i ∈ Set.Icc (0:ℝ) 1) :
    left s a t ≤ max (left s a w) (right s b w) := by
  obtain ⟨ha,hb⟩ := h k ht.mem
  have hp : b k * left s a t + a k * right s b t ≤
      b k * left s a w + a k * right s b w := by
    unfold left right
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (h i hi).1
    have hc : 0 ≤ (b k * a i - b i * a k) * (w i - t i) := by
      rcases lt_trichotomy (b k/a k) (b i/a i) with hl|he|hr
      · rw [ht.first i hi hl]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
          ((div_lt_div_iff₀ ha hi').mp hl).le) (sub_nonpos.mpr (hw i hi).2)
      · rw [(div_eq_div_iff ha.ne' hi'.ne').mp he,sub_self,zero_mul]
      · rw [ht.last i hi hr,sub_zero]
        exact mul_nonneg (sub_nonneg.mpr ((div_lt_div_iff₀ hi' ha).mp hr).le) (hw i hi).1
    linarith
  have he := ht.balance
  rw [zero_add,zero_add] at he
  rw [← he] at hp
  by_contra! hn
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hn
  exact (add_lt_add (mul_lt_mul_of_pos_left hu hb) (mul_lt_mul_of_pos_left hv ha)).not_ge hp

end AuditF
end
end RenewalQEC.Methods
