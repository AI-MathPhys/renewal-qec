import RenewalQEC.GFlipRead
import RenewalQEC.GIncidence
import RenewalQEC.GPacking

/-! # G.5. Four affected early bits per site and the exact posterior ratios -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m : ℕ} {p v w q r : ℝ}

theorem affected {s : Pair m} {o : Out m} (hl : outcome s.1 = o)
    (hr : outcome s.2 = opposite o) (i : Early m) (h : s.1.2 i ≠ s.2.2 i) :
    ∃ u, differs s u ∧ touches i.1 u := by
  by_contra! hn
  have he {u} (hu : touches i.1 u) : s.1.1 u = s.2.1 u := by
    by_contra hd; exact hn u hd hu
  let f (b : Trial m) (u : Pos m) := (b.1 u).1 i.2
  have hp (a : Axis m) (ha : a = i.1.1.castSucc ∨ a = i.1.1.succ) :
      piece (f s.1) i.1 a = piece (f s.2) i.1 a := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : bucket i.1.1 j = i.1.2
    · simp only [f,he (u := (a,j)) ⟨ha,hj⟩]
    · simp [hj]
  have hc : checkSign (f s.1) i.1 = checkSign (f s.2) i.1 :=
    congrArg₂ (· * ·) (hp _ (.inl rfl)) (hp _ (.inr rfl))
  have hx (b : Trial m) : paritySign ((outcome b).1 i.1 (some i.2)) =
      checkSign (f b) i.1 * paritySign (b.2 i) := by
    exact decode (by rw [mul_pow,check_unit,Methods.Patch.unit,one_mul])
  have h1 := hx s.1
  have h2 := hx s.2
  rw [hl,hc] at h1
  rw [hr] at h2
  have h3 : checkSign (f s.2) i.1 ≠ 0 := by
    intro e
    have := check_unit (f s.2) i.1
    simp [e] at this
  exact h (sign_inj (mul_left_cancel₀ h3 (h1.symm.trans h2)))

theorem four_bits {s : Pair m} {o : Out m} (hl : outcome s.1 = o)
    (hr : outcome s.2 = opposite o) :
    changes s.1.2 s.2.2 ≤ 4*(disagreements s:ℝ) := by
  classical
  let D := univ.filter fun u : Pos m => s.1.1 u ≠ s.2.1 u
  let B := univ.filter fun i : Early m => s.1.2 i ≠ s.2.2 i
  have hs : B ⊆ D.biUnion (fun u => adjacent u ×ˢ (univ : Finset (Fin 2))) := by
    intro i hi
    obtain ⟨u,hu,hg⟩ := affected hl hr i (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,mem_univ _⟩⟩
  have hb : B.card ≤ 4*disagreements s := by
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    trans ∑ _u ∈ D, 4
    · refine sum_le_sum fun u _ => ?_
      rw [card_product,card_univ,Fintype.card_fin]
      have := two_checks u
      omega
    · rw [sum_const,smul_eq_mul,volume,mul_comm]
  have he : changes s.1.2 s.2.2 = (B.card:ℝ) := by
    simp [changes,B,card_filter,ite_not]
  rw [he]
  exact_mod_cast hb

theorem swap_ratio (hq : q ∈ Set.Ioo (0:ℝ) 1) (p v r : ℝ) (o : Out m) (i : Early m) :
    mass p v q r (flipOut i o) = ∑ s, restricted p v q r o s*bitRatio q (s.2 i) := by
  rw [record_swap]
  refine sum_congr rfl fun s _ => ?_
  unfold restricted
  split
  · have he : (∏ j ∈ univ.erase i, bern q ((flipNoise i s).2 j)) =
        ∏ j ∈ univ.erase i, bern q (s.2 j) :=
      prod_congr rfl fun j hj => by simp only [flipNoise,if_neg (mem_erase.mp hj).1]
    have hn : 0 < bitProb (s.2 i) q := by
      unfold bitProb; split
      · exact hq.1
      · exact sub_pos.mpr hq.2
    unfold raw bitRatio
    rw [← mul_prod_erase _ (fun j => bern q ((flipNoise i s).2 j)) (mem_univ i),
      ← mul_prod_erase _ (fun j => bern q (s.2 j)) (mem_univ i),he]
    simp only [flipNoise,ite_true]
    unfold bitProb at hn ⊢
    unfold bern
    field_simp
  · rw [zero_mul]

end
end RenewalQEC.Distance.Surface.Square
