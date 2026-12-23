import RenewalQEC.GFoldTransfer

/-! # G.5. Exact forward numerators with perfect terminal readout -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Integer
noncomputable section
open Real Finset
variable {V Q n : ℕ}


def perfect (V Q : ℕ) (X : Fin 3 → ℕ) (z : Symbol) (j : Fin 3) :=
  (∑ i, X i * link Q z.2 (masks i) (masks j)) * original V z.1 j

theorem exact_row (hV : V ≤ 1000) (b : Bool) (j : Fin 3) :
    initial (V/1000:ℝ) 0 b (masks j) = original V b j / (100000:ℝ) := by
  simp [initial,read_rows,original_eq hV]

theorem exact_update (hV : V ≤ 1000) (hQ : 0 < Q)
    (X : Fin 3 → ℕ) (x : Vec) (hx : ∀ i, x (masks i) = X i / (n:ℝ)^4)
    (hz : ∀ h, h ∉ Set.range masks → x h = 0) (z : Symbol) (j : Fin 3) :
    forward (V/1000:ℝ) (1/Q) 0 z x (masks j) = perfect V Q X z j / (den 1 Q n:ℝ) := by
  unfold forward
  let m : Fin 3 ↪ Mask 2 := ⟨masks,masks_inj⟩
  rw [← sum_subset (subset_univ (univ.map m)) (by
    intro i _ hi
    have h : i ∉ Set.range masks := by
      rintro ⟨k,rfl⟩; exact hi (mem_map.mpr ⟨k,mem_univ _,rfl⟩)
    rw [hz i h,zero_mul]),sum_map]
  simp only [m,Function.Embedding.coeFn_mk,hx,exact_row hV,link_eq hQ,perfect,den,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,mul_one,sum_mul,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem perfect_le (hV : V ≤ 1000) (hQ : 0 < Q) {X : Fin 3 → ℕ}
    (hx : ∀ i, X i ≤ n^4) (z : Symbol) (j : Fin 3) :
    perfect V Q X z j ≤ 3*den 1 Q n := by
  have h : ∑ i, X i * link Q z.2 (masks i) (masks j) ≤ 3*(n^4*Q^2) :=
    (sum_le_sum fun i _ => Nat.mul_le_mul (hx i) (link_le hQ _ _ _)).trans_eq
      (by simp)
  exact (Nat.mul_le_mul h (original_le hV _ _)).trans_eq (by unfold den;ring)

theorem perfect_scale :
    3*den 1 1000 18 < 2^62 ∧ 3*den 1 125 24 < 2^62 ∧
    3*den 1 125 10 < 2^62 ∧ 3*den 1 500 26 < 2^62 ∧ 3*den 1 50 9 < 2^62 := by
  norm_num [den]

theorem perfect_size (hn : n ≤ 32) : 2*6*(n+1)^3 < 2^31 := by
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 3)).trans_lt
    (by norm_num)

end
end RenewalQEC.Distance.Surface.Line.Grid.Integer
