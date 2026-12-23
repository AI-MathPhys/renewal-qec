import RenewalQEC.GRoundedRows
import RenewalQEC.GLineRows

/-! # G.4. Exact integer entries of the forward update -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Integer
noncomputable section
open Real Finset
variable {V R Q n : ℕ}

def original (V : ℕ) (b : Bool) : Fin 3 → ℕ :=
  if b then ![3000-3*V,3000,3000-3*V] else ![91000+3*V,0,3*V]

def row (V R : ℕ) (b : Bool) (j : Fin 3) :=
  original V b j*(R-1)+original V (!b) j

def noisy (Q : ℕ) (b : Bool) := if b then 1 else Q-1

def link (Q : ℕ) (y u w : Mask 2) := ∏ j, noisy Q (y j ^^ u j ^^ w j)

def update (V R Q : ℕ) (X : Fin 3 → ℕ) (z : Symbol) (j : Fin 3) :=
  (∑ i, X i * link Q z.2 (masks i) (masks j)) * row V R z.1 j

def den (R Q n : ℕ) := 100000*R*Q^2*n^4

theorem original_eq (hV : V ≤ 1000) (b : Bool) (j : Fin 3) :
    rows 0.03 (V/1000:ℝ) b j = original V b j / (100000:ℝ) := by
  have hf : 3*V ≤ 3000 := by omega
  cases b <;> fin_cases j <;>
    norm_num [original,rows,Nat.cast_sub hf] <;> ring

theorem row_eq (hV : V ≤ 1000) (hR : 0 < R) (b : Bool) (j : Fin 3) :
    initial (V/1000:ℝ) (1/R) b (masks j) = row V R b j / (100000*(R:ℝ)) := by
  rw [initial,read_rows,original_eq hV,original_eq hV,row]
  push_cast [Nat.cast_sub hR]
  field_simp

theorem noisy_eq (hQ : 0 < Q) (b : Bool) : bern (1/(Q:ℝ)) b = noisy Q b / (Q:ℝ) := by
  cases b <;> simp [bern,noisy,Nat.cast_sub hQ]
  field_simp

theorem link_eq (hQ : 0 < Q) (y u w : Mask 2) :
    Line.edge (1/(Q:ℝ)) y u w = link Q y u w / (Q:ℝ)^2 := by
  simp only [Line.edge,noisy_eq hQ,link,Nat.cast_prod,prod_div_distrib,prod_const,
    card_univ,Fintype.card_fin]

theorem masks_inj : Function.Injective masks := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem update_eq (hV : V ≤ 1000) (hR : 0 < R) (hQ : 0 < Q)
    (X : Fin 3 → ℕ) (x : Vec) (hx : ∀ i, x (masks i) = X i / (n:ℝ)^4)
    (hz : ∀ h, h ∉ Set.range masks → x h = 0) (z : Symbol) (j : Fin 3) :
    forward (V/1000:ℝ) (1/Q) (1/R) z x (masks j) = update V R Q X z j / (den R Q n:ℝ) := by
  unfold forward
  let m : Fin 3 ↪ Mask 2 := ⟨masks,masks_inj⟩
  rw [← sum_subset (subset_univ (univ.map m)) (by
    intro i _ hi
    have h : i ∉ Set.range masks := by
      rintro ⟨k,rfl⟩; exact hi (mem_map.mpr ⟨k,mem_univ _,rfl⟩)
    rw [hz i h,zero_mul]),sum_map]
  simp only [m,Function.Embedding.coeFn_mk,hx,row_eq hV hR,link_eq hQ,update,den,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,sum_mul,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end RenewalQEC.Distance.Surface.Line.Grid.Integer
