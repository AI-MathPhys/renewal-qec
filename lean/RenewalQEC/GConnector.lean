import RenewalQEC.GHalves

/-! # G.5. A connecting row with two alternating half partitions

All odd groups and all but the last even group determine the row. There
are exactly as many independent group bits as sites. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m : ℕ}

abbrev Ends (m : ℕ) := Fin (m+1) → Bool

def stripeSign (x : Axis m → Bool) (i : ℕ) (k : Fin (m+1)) :=
  ∏ j : Axis m, if groupAt i j = k then paritySign (x j) else 1

def stripe (x : Axis m → Bool) (i : ℕ) : Ends m :=
  fun k => encode (stripeSign x i k)

theorem stripe_exact (x : Axis m → Bool) (i : ℕ) (k : Fin (m+1)) :
    paritySign (stripe x i k) = stripeSign x i k := by
  refine decode ?_
  unfold stripeSign
  rw [← prod_pow]
  refine prod_eq_one fun j _ => ?_
  split
  · exact Methods.Patch.unit _
  · simp

theorem stripe_total (x : Axis m → Bool) (i : ℕ) :
    (∏ k, paritySign (stripe x i k)) = ∏ j, paritySign (x j) := by
  simp only [stripe_exact,stripeSign]
  rw [prod_comm]
  simp

theorem left_end (x : Axis m → Bool) : stripeSign x 1 0 = paritySign (x 0) := by
  have eq (j : Axis m) : groupAt 1 j = 0 ↔ j = 0 := by
    simp only [groupAt,Fin.ext_iff,Fin.val_zero]
    omega
  simp [stripeSign,eq]

def parityAt (i : Fin (2*m)) := i.val%2
def linkAt (i : Fin (2*m)) : Fin (m+1) := ⟨(i.val+1)/2,by omega⟩

theorem stripe_pair (x : Axis m → Bool) (i : Fin (2*m)) :
    stripeSign x (parityAt i) (linkAt i) = paritySign (x i.castSucc)*paritySign (x i.succ) := by
  have eq (j : Axis m) :
      (if groupAt (parityAt i) j = linkAt i then paritySign (x j) else 1) =
        (if j = i.castSucc then paritySign (x j) else 1) *
        (if j = i.succ then paritySign (x j) else 1) := by
    have h : groupAt (parityAt i) j = linkAt i ↔ j = i.castSucc ∨ j = i.succ := by
      simp only [groupAt,parityAt,linkAt,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
      omega
    by_cases a : j = i.castSucc
    · have b : j ≠ i.succ := by rw [a]; simp [Fin.ext_iff]
      simp only [if_pos (h.mpr (.inl a)),if_pos a,if_neg b,mul_one]
    by_cases b : j = i.succ
    · rw [if_pos (h.mpr (.inr b)),if_neg a,if_pos b,one_mul]
    rw [if_neg (mt h.mp (not_or.mpr ⟨a,b⟩)),if_neg a,if_neg b,mul_one]
  simp only [stripeSign,eq,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

def constraints (x : Axis m → Bool) : Ends m × (Fin m → Bool) :=
  (stripe x 1,fun k => stripe x 0 k.castSucc)

theorem all_pairs {x y : Axis m → Bool} (h : constraints x = constraints y)
    (i : Fin (2*m)) :
    paritySign (x i.castSucc)*paritySign (x i.succ) =
      paritySign (y i.castSucc)*paritySign (y i.succ) := by
  rw [← stripe_pair,← stripe_pair,← stripe_exact,← stripe_exact]
  apply congrArg paritySign
  by_cases he : parityAt i = 0
  · have hk : (linkAt i).val < m := by
      unfold parityAt at he
      simp only [linkAt]; omega
    rw [he]
    exact congrFun (congrArg Prod.snd h) ⟨_,hk⟩
  have ho : parityAt i = 1 := by unfold parityAt at *; omega
  rw [ho]
  exact congrFun (congrArg Prod.fst h) _

theorem sign_inj : Function.Injective paritySign := by
  intro a b h
  cases a <;> cases b
  · rfl
  · norm_num [paritySign] at h
  · norm_num [paritySign] at h
  · rfl

theorem independent : Function.Injective (@constraints m) := by
  intro x y h
  suffices ∀ i, paritySign (x i) = paritySign (y i) by
    funext i
    have he := this i
    exact sign_inj he
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [← left_end,← left_end,← stripe_exact,← stripe_exact]
    exact congrArg paritySign (congrFun (congrArg Prod.fst h) 0)
  | succ i ih =>
    have he := all_pairs h i
    rw [ih] at he
    exact mul_left_cancel₀ (show paritySign (y i.castSucc) ≠ 0 from
      (by simp [paritySign];split <;> norm_num)) he

theorem connector (A B : Ends m) :
    (∃ x : Axis m → Bool, stripe x 0 = A ∧ stripe x 1 = B) ↔
      (∏ k, paritySign (A k)) = ∏ k, paritySign (B k) := by
  constructor
  · rintro ⟨x,rfl,rfl⟩
    rw [stripe_total,stripe_total]
  intro he
  have hb : Function.Bijective (@constraints m) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨independent,?_⟩
    simp only [Ends,Axis,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,← pow_add]
    rw [show 2*m+1=m+1+m by omega]
  obtain ⟨x,hx⟩ := hb.2 (B,fun j => A j.castSucc)
  have ht : stripe x 1 = B := congrArg Prod.fst hx
  have hj (j : Fin m) : stripe x 0 j.castSucc = A j.castSucc :=
    congrFun (congrArg Prod.snd hx) j
  have hz : (∏ k, paritySign (stripe x 0 k)) = ∏ k, paritySign (A k) := by
    rw [stripe_total,he,← ht,stripe_total]
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at hz
  simp only [hj] at hz
  have hn : (∏ j : Fin m, paritySign (A j.castSucc)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => by cases A j.castSucc <;> norm_num [paritySign]
  have he' := mul_left_cancel₀ hn hz
  refine ⟨x,?_,ht⟩
  funext j
  cases j using Fin.lastCases with
  | cast j => exact hj j
  | last =>
    exact sign_inj he'

theorem join_odd {a b : Vector3 m} (ha : odd a) (hb : odd b) :
    ∃ x : Axis m → Bool, stripe x 0 = (fun k => (a k).2) ∧
      stripe x 1 = (fun k => (b k).2) :=
  (connector _ _).mpr (Eq.trans ha (Eq.symm hb))

end
end RenewalQEC.Distance.Surface.Square
