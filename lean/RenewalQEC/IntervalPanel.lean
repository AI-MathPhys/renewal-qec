import RenewalQEC.IntervalChange

/-! # Many distinct count vectors in a fixed width likelihood window -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset
variable {k j i t n : ℕ} {q s R B α : ℝ}

def panel (j : ℕ) (s : ℝ) := (range ⌊s⌋₊).image (fun i => j/2+⌊s⌋₊+1+i)

theorem panel_size (j : ℕ) (hs : 2 ≤ s) : s/2 ≤ ((panel j s).card:ℝ) := by
  have hi : Function.Injective (fun i : ℕ => j/2+⌊s⌋₊+1+i) := fun _ _ h => Nat.add_left_cancel h
  rw [panel,card_image_of_injective _ hi,card_range]
  linarith [Nat.lt_floor_add_one s]

theorem panel_bounds (hs : 2 ≤ s) (ht : t ∈ panel j s) :
    j/2 ≤ t ∧ (t:ℝ) ≤ ↑(j/2:ℕ)+3*s ∧ s ≤ 2*(t:ℝ)-j ∧ 2*(t:ℝ)-j ≤ 5*s := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have h : (i:ℝ) < ⌊s⌋₊ := by exact_mod_cast mem_range.mp hi
  have hx := Nat.floor_le (by linarith : 0 ≤ s)
  have hy := Nat.lt_floor_add_one s
  have h1 : 2*(↑(j/2:ℕ):ℝ) ≤ j := by exact_mod_cast (show 2*(j/2) ≤ j by omega)
  have h2 : (j:ℝ) ≤ 2*↑(j/2:ℕ)+1 := by exact_mod_cast (show j ≤ 2*(j/2)+1 by omega)
  refine ⟨by omega,?_⟩
  push_cast
  refine ⟨by linarith,by linarith [Nat.cast_nonneg (α := ℝ) i],by linarith⟩

theorem round_score (k : ℕ) (hR : 0 < R) {l : ℝ} (hl : 0 ≤ l) :
    ∃ i : ℕ, k/2 ≤ i ∧ 0 ≤ 2*(i:ℝ)-k ∧
      |2*(i:ℝ)-k-R*l| ≤ 2 ∧ (i:ℝ) ≤ ↑(k/2:ℕ)+R*l/2+1 := by
  refine ⟨k/2+⌊R*l/2⌋₊+1,by omega,?_⟩
  have ht := Nat.floor_le (by positivity : 0 ≤ R*l/2)
  have hh := Nat.lt_floor_add_one (R*l/2)
  have h1 : 2*(↑(k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show 2*(k/2) ≤ k by omega)
  have h2 : (k:ℝ) ≤ 2*↑(k/2:ℕ)+1 := by exact_mod_cast (show k ≤ 2*(k/2)+1 by omega)
  push_cast
  rw [abs_le]
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) ⌊R*l/2⌋₊],⟨by linarith,by linarith⟩,by linarith⟩

theorem good_counts (hq : 3/4 < q) (hq' : q < 1) (ha : α = (1-q)/2)
    (hs : 16 ≤ s) (hu : 1 ≤ α*s)
    (hn : (k:ℝ)+j=s^2) (h : |center q k j| ≤ s) :
    α*s^2 ≤ k ∧ α*s^2 ≤ j ∧ 2*j ≤ k ∧ 0 < j := by
  unfold center at h
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have he : ((k:ℝ)+j)*q=s^2*q := congrArg (fun x => x*q) hn
  have h4 : α*s^2 = (1-q)/2*s^2 := by rw [ha]
  have h3 : 0 < α := by linarith
  have hj : α*s^2 ≤ j := by
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ s by linarith),
      congrArg (fun x => x*s^2) ha]
  have hk : 2*(j:ℝ) ≤ k := by
    nlinarith [mul_lt_mul_of_pos_right hq (by nlinarith : 0 < s^2)]
  have hj' : (0:ℝ) < j := lt_of_lt_of_le (mul_pos h3 (sq_pos_of_pos (by linarith))) hj
  exact ⟨by linarith,hj,by exact_mod_cast hk,by exact_mod_cast hj'⟩

theorem local_choose (hs : 16 ≤ s) (ha : 0 < α) (ha' : α ≤ 1)
    (hb : 1 ≤ B) (hu : 8*B ≤ α*s)
    (hk : α*s^2 ≤ (k:ℝ)) (hi : k/2 ≤ i) (ht : (i:ℝ) ≤ ↑(k/2:ℕ)+B*α*s) :
    i ≤ k ∧ 4*i ≤ 3*k ∧
    (2:ℝ)^k ≤ 4*exp (12*B^2)*√((k:ℝ)+1)*k.choose i := by
  have hs' : 0 < s := by linarith
  have hk0 : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have he : α*s ≤ √(k:ℝ) := (le_sqrt (by positivity) hk0.le).mpr (by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : α^2 ≤ α) (sq_nonneg s)).trans hk)
  have hh : (8:ℝ)*(B*α*s) ≤ k := by
    nlinarith [mul_le_mul_of_nonneg_right hu (mul_pos ha hs').le,
      mul_le_mul_of_nonneg_right (by nlinarith : α^2 ≤ α) (sq_nonneg s)]
  have hl : 2*(↑(k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show 2*(k/2) ≤ k by omega)
  have hx : 4*i ≤ 3*k := by exact_mod_cast (show 4*(i:ℝ) ≤ 3*k by linarith)
  refine ⟨by omega,hx,?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hi
  push_cast at ht
  exact window_floor (by exact_mod_cast hk0)
    (by linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ B by linarith)]) hb (by linarith)

end
end RenewalQEC.Distance.Interval
