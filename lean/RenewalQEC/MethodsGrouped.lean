import RenewalQEC.MethodsTradeoff

/-! # F.5. Pooling records with proportional normalized disagreement margins

Within a bucket the same scalar multiplies both gaps. An arbitrary decoder
is represented exactly by its weighted mean action in each bucket, after
orienting each record toward B. The reverse map is constant on buckets.
-/
namespace RenewalQEC.Methods
noncomputable section
open Distance
namespace AuditF

variable {Y G : Type*} [Fintype Y] [DecidableEq G]

def bucket (s : Finset Y) (g : Y → G) (j : G) := s.filter fun i => g i = j
def mass (s : Finset Y) (g : Y → G) (u : Y → ℝ) (j : G) := ∑ i ∈ bucket s g j, u i
def mean (s : Finset Y) (g : Y → G) (u t : Y → ℝ) (j : G) :=
  (∑ i ∈ bucket s g j, u i*t i) / mass s g u j

variable {s : Finset Y} {g : Y → G} {u : Y → ℝ}

omit [Fintype Y] in
theorem bucket_pos (hu : ∀ i ∈ s, 0 < u i) (j : G) (hj : j ∈ s.image g) :
    0 < mass s g u j := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.sum_pos (fun _ h => hu _ (Finset.mem_filter.mp h).1)
    ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩

omit [Fintype Y] in
theorem mean_bounds (hu : ∀ i ∈ s, 0 < u i) {t : Y → ℝ}
    (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1) (j : G) (hj : j ∈ s.image g) :
    mean s g u t j ∈ Set.Icc (0:ℝ) 1 := by
  have hm := bucket_pos hu j hj
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hu i (Finset.mem_filter.mp hi).1).le (ht i (Finset.mem_filter.mp hi).1).1) hm.le
  · apply (div_le_one hm).mpr
    exact Finset.sum_le_sum fun i hi => mul_le_of_le_one_right
      (hu i (Finset.mem_filter.mp hi).1).le (ht i (Finset.mem_filter.mp hi).1).2

omit [Fintype Y] in
theorem compress {a b : Y → ℝ} {x y : G → ℝ}
    (hu : ∀ i ∈ s, 0 < u i) (hp : ∀ i ∈ s, a i = u i*x (g i) ∧ b i = u i*y (g i))
    (t : Y → ℝ) :
    left s a t = left (s.image g) (fun j => mass s g u j*x j) (mean s g u t) ∧
    right s b t = right (s.image g) (fun j => mass s g u j*y j) (mean s g u t) := by
  have hs (f : Y → ℝ) : ∑ i ∈ s, f i = ∑ j ∈ s.image g, ∑ i ∈ bucket s g j, f i :=
    (Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem g hi) f).symm
  constructor
  · unfold left; rw [hs]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only
    rw [mean,mul_comm (mass s g u j),mul_assoc,mul_div_cancel₀ _ (bucket_pos hu j hj).ne',
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨his,he⟩ := Finset.mem_filter.mp hi
    rw [(hp i his).1,he]; ring
  · unfold right; rw [hs]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only
    rw [mean,mul_comm (mass s g u j),mul_assoc,mul_sub,mul_one,
      mul_div_cancel₀ _ (bucket_pos hu j hj).ne',mass,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨his,he⟩ := Finset.mem_filter.mp hi
    rw [(hp i his).2,he]; ring

omit [Fintype Y] in
theorem mean_const (hu : ∀ i ∈ s, 0 < u i) (t : G → ℝ) (j : G) (hj : j ∈ s.image g) :
    mean s g u (t ∘ g) j = t j := by
  rw [mean,div_eq_iff (bucket_pos hu j hj).ne',mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.comp_apply,(Finset.mem_filter.mp hi).2,mul_comm]

theorem grouped_optimal {A B : Table Y} (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    {x y : G → ℝ} (hu : ∀ i ∈ conflicts A B, 0 < u i)
    (hp : ∀ i ∈ conflicts A B, gap A i = u i*x (g i) ∧ gap B i = u i*y (g i))
    {k : G} {t : G → ℝ}
    (ht : Plan ((conflicts A B).image g)
      (fun j => mass (conflicts A B) g u j*x j) (fun j => mass (conflicts A B) g u j*y j)
      0 0 k t) :
    minimax A B = left ((conflicts A B).image g)
      (fun j => mass (conflicts A B) g u j*x j) t := by
  let s := conflicts A B
  let a := fun j => mass s g u j*x j
  let b := fun j => mass s g u j*y j
  have h : ∀ j ∈ s.image g, 0 < a j ∧ 0 < b j := by
    intro j hj
    have hm := bucket_pos hu j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hx,hy⟩ := gap_pos ha hb i hi
    rw [(hp i hi).1] at hx
    rw [(hp i hi).2] at hy
    exact ⟨mul_pos hm (pos_of_mul_pos_right hx (hu i hi).le),
      mul_pos hm (pos_of_mul_pos_right hy (hu i hi).le)⟩
  apply le_antisymm
  · have ht' : ∀ i ∈ s, (t ∘ g) i ∈ Set.Icc (0:ℝ) 1 :=
      fun i hi => ht.prob _ (Finset.mem_image_of_mem _ hi)
    apply le_trans (minimax_le A B (LP.coin _ (valid ht')) ha.le).2
    rw [realized A B _ ht',score,(compress hu hp _).1,(compress hu hp _).2]
    have eq := ht.balance
    rw [zero_add,zero_add] at eq
    apply max_le
    · exact le_of_eq (Finset.sum_congr rfl fun j hj => by rw [mean_const hu t j hj])
    · rw [eq]
      exact le_of_eq (Finset.sum_congr rfl fun j hj => by rw [mean_const hu t j hj])
  · obtain ⟨δ,hδ⟩ := minimax_attained A B
    rw [← hδ]
    apply le_trans _ (lower ha hb δ)
    rw [score,(compress hu hp _).1,(compress hu hp _).2]
    apply best h ht
    apply mean_bounds hu
    intro i _
    obtain ⟨h₁,h₂⟩ := LP.bounds δ i
    unfold orient
    split <;> constructor <;> linarith

end AuditF
end
end RenewalQEC.Methods
