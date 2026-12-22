import RenewalQEC.GSharpMenu

/-! # G.3. A square-root mesh and a uniform Gaussian row sum -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval
variable {N m : ℕ}

def node (N : ℕ) (i : Fin (N+1)) : ℝ := 0.03 + 0.07 * (i.val:ℝ)/N

theorem node_mem (hN : 0 < N) (i : Fin (N+1)) : node N i ∈ J := by
  have h : (i.val:ℝ) ≤ N := by exact_mod_cast (show i.val ≤ N by omega)
  unfold node
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have h' : 0.07*(i.val:ℝ)/N ≤ 0.07 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem bracket (hN : 0 < N) {v : ℝ} (hv : v ∈ J) :
    ∃ i j : Fin (N+1), node N i ≤ v ∧ v ≤ node N j ∧
      node N j-node N i ≤ 1/(N:ℝ) := by
  let z := (v-0.03)*N/0.07
  have hl : 0 ≤ z := div_nonneg (mul_nonneg (sub_nonneg.mpr hv.1) (by positivity)) (by norm_num)
  have hu : z ≤ N := by
    unfold z
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [hv.2]
  have h1 := Nat.floor_le hl
  have h2 := Nat.le_ceil z
  have h3 := Nat.lt_floor_add_one z
  have h4 := Nat.ceil_lt_add_one hl
  have hi : ⌊z⌋₊ ≤ N := by exact_mod_cast h1.trans hu
  have hj : ⌈z⌉₊ ≤ N := Nat.ceil_le.mpr hu
  refine ⟨⟨_,Nat.lt_succ_of_le hi⟩,⟨_,Nat.lt_succ_of_le hj⟩,?_⟩
  have h : 0 < (N:ℝ) := by exact_mod_cast hN
  simp only [node]
  have hz : z*0.07 = (v-0.03)*N := div_mul_cancel₀ _ (by norm_num)
  have he : (⌊z⌋₊:ℝ)*0.07 ≤ z*0.07 := mul_le_mul_of_nonneg_right h1 (by norm_num)
  have he' : z*0.07 ≤ (⌈z⌉₊:ℝ)*0.07 := mul_le_mul_of_nonneg_right h2 (by norm_num)
  constructor
  · rw [← le_sub_iff_add_le',div_le_iff₀ h]; linarith only [he,hz]
  constructor
  · rw [← sub_le_iff_le_add',le_div_iff₀ h]; linarith only [he',hz]
  · rw [add_sub_add_left_eq_sub,← sub_div,div_le_div_iff_of_pos_right h]; linarith only [h3,h4]

theorem mesh_size (m : ℕ) : ∃ N : ℕ, 0 < N ∧ widthD m ≤ (N:ℝ)^2 ∧ (N:ℝ)^2 ≤ 4*widthD m := by
  let N := ⌈√(widthD m)⌉₊
  have hp := width_pos m
  have hs : 1 ≤ √(widthD m) := (le_sqrt (by norm_num) hp.le).mpr (by unfold widthD; simp)
  have hl : √(widthD m) ≤ N := Nat.le_ceil _
  have hu : (N:ℝ) < √(widthD m)+1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  refine ⟨N,by exact_mod_cast (by linarith : 0 < (N:ℝ)),?_,?_⟩
  · exact (sq_sqrt hp.le).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) hl _)
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)) (by linarith : (N:ℝ) ≤ 2*√(widthD m)) 2
    rwa [mul_pow,sq_sqrt hp.le,show (2:ℝ)^2=4 by norm_num] at h

def geometric := exp (-0.0000002)

theorem decay_step (hN : 0 < N) (hu : (N:ℝ)^2 ≤ 4*widthD m)
    (i j : Fin (N+1)) (k : ℕ) (hk : j.val = i.val + k ∨ i.val = j.val+k) :
    decay (node N i) (node N j)^(2*m+1) ≤ geometric^k := by
  have hp := width_pos m
  have hz : (0:ℝ) < N := by exact_mod_cast hN
  have he : (node N i-node N j)^2 = (0.07*(k:ℝ))^2/(N:ℝ)^2 := by
    unfold node
    rcases hk with h|h <;> rw [h,Nat.cast_add] <;> ring
  have hs : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show k ≤ k^2 by nlinarith)
  rw [decay,geometric,← exp_nat_mul,← exp_nat_mul,exp_le_exp,he]
  have hcast : (↑(2*m+1):ℝ) = widthD m := by unfold widthD; push_cast; rfl
  rw [hcast,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hs hp.le,mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) k)]

theorem row_sum (hN : 0 < N) (hu : (N:ℝ)^2 ≤ 4*widthD m) (i : Fin (N+1)) :
    ∑ j, decay (node N i) (node N j)^(2*m+1) ≤ 2/(1-geometric) := by
  have hg : 0 < geometric := exp_pos _
  have hg' : geometric < 1 := exp_lt_one_iff.mpr (by norm_num)
  let F (k : ℕ) (j : Fin (N+1)) :=
    (if j.val = i.val+k then geometric^k else 0) +
    (if i.val = j.val+k then geometric^k else 0)
  have hn (k j) : 0 ≤ F k j := by unfold F; split_ifs <;> positivity
  have h1 (j : Fin (N+1)) :
      decay (node N i) (node N j)^(2*m+1) ≤ ∑ k ∈ range (N+1), F k j := by
    obtain ⟨k,hk,hh⟩ : ∃ k ∈ range (N+1), j.val = i.val+k ∨ i.val = j.val+k := by
      rcases le_total i.val j.val with h|h
      · exact ⟨j.val-i.val,mem_range.mpr (by omega),Or.inl (by omega)⟩
      · exact ⟨i.val-j.val,mem_range.mpr (by omega),Or.inr (by omega)⟩
    refine (decay_step hN hu i j k hh).trans (le_trans ?_
      (single_le_sum (f := fun l => F l j) (fun _ _ => hn _ _) hk))
    simp only [F]; split_ifs <;> first | omega | linarith [pow_pos hg k]
  have hb (k : ℕ) (p : Fin (N+1) → Prop) [DecidablePred p]
      (h : ∀ x y, p x → p y → x = y) :
      ∑ j, (if p j then geometric^k else 0) ≤ geometric^k := by
    by_cases he : ∃ j, p j
    · obtain ⟨j,hj⟩ := he
      rw [Fintype.sum_eq_single j (fun x hx => if_neg (fun hh => hx (h x j hh hj))),if_pos hj]
    · push Not at he; simp [he,hg.le]
  refine (sum_le_sum (s := univ) fun j _ => h1 j).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ k ∈ range (N+1), 2*geometric^k := by
      refine sum_le_sum fun k _ => ?_
      unfold F
      rw [sum_add_distrib,two_mul]
      exact add_le_add (hb k (fun j => j.val = i.val+k) (by intros; omega))
        (hb k (fun j => i.val = j.val+k) (by intros; omega))
    _ ≤ _ := by
      rw [← mul_sum,le_div_iff₀ (sub_pos.mpr hg'),mul_assoc,geom_sum_mul_neg]
      linarith [pow_pos hg (N+1)]

end
end RenewalQEC.Distance.TwoRecords
