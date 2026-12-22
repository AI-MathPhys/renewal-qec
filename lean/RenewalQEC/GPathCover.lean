import RenewalQEC.GEnumeration

/-! # G.5. Counting the physical path cover at dyadic length -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset Real
variable {m L k n : ℕ} {s : Pair m}

open scoped Classical in
def witnessSet (m L k : ℕ) :=
  ((roots m L k).biUnion (menuAt L k)).filter fun x =>
    Function.Injective x ∧ ∀ j, (x j).2 ≠ center m

theorem witness_valid (x : ↥(witnessSet m L k)) :
    Function.Injective x.val ∧ ∀ j, (x.val j).2 ≠ center m := by
  classical
  exact (mem_filter.mp x.property).2

theorem witness_cover (hc : ∀ a, differs s a → Linked s a)
    (hd : (2*side m+k)*(4*L+1)^2 < disagreements s) :
    ∃ x : ↥(witnessSet m L k), ∀ j, differs s (x.val j) := by
  classical
  obtain ⟨S,hS,hp⟩ := roots_cover hc hd
  obtain ⟨x,hx,hi,hv⟩ := assembled (mem_filter.mp hS).2 hp
  exact ⟨⟨x,mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hS,hx⟩,hi,fun j => (hv j).1⟩⟩,
    fun j => (hv j).2⟩

theorem witness_count (m L k : ℕ) :
    (witnessSet m L k).card ≤ ((4*L+3)^2)^(4*side m+2*k)*(2*3^L)^k := by
  classical
  unfold witnessSet
  refine (card_filter_le _ _).trans (card_biUnion_le.trans
    ((sum_le_sum fun S _ => menu_count L k S).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (roots_count _ _ _)

theorem dyadic_tours (hk : side m ≤ k) (n : ℕ) :
    ((4*2^n+3)^2)^(4*side m+2*k) ≤ 8^(4*((n+3)*k)) := by
  have h1 : 4*2^n+3 ≤ 2^(n+3) := by
    rw [pow_add]
    have : 1 ≤ 2^n := Nat.one_le_pow n 2 (by decide)
    omega
  rw [← pow_mul,show (8:ℕ) = 2^3 by decide,← pow_mul]
  refine (Nat.pow_le_pow_left h1 _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left n hk])

theorem dyadic_count (hk : side m ≤ k) (n : ℕ) :
    (Fintype.card ↥(witnessSet m (2^n) k):ℝ) ≤
      8^(4*((n+3)*k))*(100*(↑(2^n:ℕ):ℝ)^2*3^(2^n:ℕ))^k := by
  rw [Fintype.card_coe]
  have h1 : 2 ≤ 100*(2^n)^2 := by
    have hh : 1 ≤ (2^n)^2 := Nat.one_le_pow _ _ (by positivity)
    omega
  have hh := (witness_count m (2^n) k).trans
    (Nat.mul_le_mul (dyadic_tours hk n) (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h1) _))
  exact_mod_cast hh

end
end RenewalQEC.Distance.Surface.Square
