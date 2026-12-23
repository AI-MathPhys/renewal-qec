import RenewalQEC.GIntegerEntry

/-! # G.4. Size checks for the forward numerators and cell products -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Integer
noncomputable section
open Real Finset
variable {V R Q n : ℕ}


theorem original_le (hV : V ≤ 1000) (b : Bool) (j : Fin 3) : original V b j ≤ 100000 := by
  cases b <;> fin_cases j <;> simp [original] <;> omega

theorem row_le (hV : V ≤ 1000) (hR : 0 < R) (b : Bool) (j : Fin 3) :
    row V R b j ≤ 100000*R := by
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right (R-1) (original_le hV b j))
    (original_le hV (!b) j)) ?_
  rw [show 100000*(R-1)+100000 = 100000*(R-1+1) by ring,Nat.sub_add_cancel hR]

theorem link_le (hQ : 0 < Q) (y u w : Mask 2) : link Q y u w ≤ Q^2 := by
  have hl (b) : noisy Q b ≤ Q := by unfold noisy; split <;> omega
  refine (prod_le_prod' (s := univ) (fun i _ => hl (y i ^^ u i ^^ w i))).trans_eq ?_
  simp

theorem update_le (hV : V ≤ 1000) (hR : 0 < R) (hQ : 0 < Q) {X : Fin 3 → ℕ}
    (hx : ∀ i, X i ≤ n^4) (z : Symbol) (j : Fin 3) :
    update V R Q X z j ≤ 3*den R Q n := by
  have h : ∑ i, X i * link Q z.2 (masks i) (masks j) ≤ 3*(n^4*Q^2) :=
    (sum_le_sum fun i _ => Nat.mul_le_mul (hx i) (link_le hQ _ _ _)).trans_eq
      (by simp)
  exact (Nat.mul_le_mul h (row_le hV hR _ _)).trans_eq (by unfold den;ring)

theorem update_fits (hV : V ≤ 1000) (hR : 0 < R) (hQ : 0 < Q) {X : Fin 3 → ℕ}
    (hx : ∀ i, X i ≤ n^4) (hd : 3*den R Q n < 2^64) (z : Symbol) (j : Fin 3) :
    update V R Q X z j < 2^64 := (update_le hV hR hQ hx z j).trans_lt hd

theorem wide_product {a k : ℕ} (ha : a < 2^64) (hk : k ≤ 48) : a*k^4 < 2^128 := by
  exact (Nat.mul_le_mul ha.le (Nat.pow_le_pow_left hk 4)).trans_lt (by norm_num)

theorem chart_size (hn : n ≤ 48) : 2*9*(n+1)^4 < 2^31 := by
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 4)).trans_lt
    (by norm_num)

theorem reported :
    3*den 125 1000 14 < 2^64 ∧ 3*den 125 500 19 < 2^64 ∧
    3*den 125 125 17 < 2^64 := by norm_num [den]

end
end RenewalQEC.Distance.Surface.Line.Grid.Integer
