import RenewalQEC.DistanceOrders

/-! # Supplement A. Proportional readout on the three-qubit code

Count sites with nontrivial words and flipped check bits. At each path
the probability factors as a power of p times a continuous weight. Even
a forbidden word can be included, with zero weight.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau

abbrev Obs := Record 2 2
abbrev Path := Chain 2 2

def isFault (t : Bool) (x : Mask 2) : Bool := t || x 0 || x 1

def category (t : Bool) (x : Mask 2) (w : ℕ) :=
  if t then (if x 0 = x 1 then 4-w else if x 1 then 4 else 0)
  else if x 0 = x 1 then (if x 0 then w else 4) else 0

def siteFactor (t : Bool) (x : Mask 2) (p v : ℝ) :=
  if t then (if x 0 = x 1 then 1-v else if x 1 then 1 else 0)
  else if x 0 = x 1 then (if x 0 then v else 1-2*p-p*(1-v)) else 0

theorem site_exact (p v : ℝ) (t : Bool) (x : Mask 2) :
    source 2 p v (x,t) = p^(isFault t x).toNat * siteFactor t x p v := by
  have h0 : x = flat 2 false ↔ x 0 = false ∧ x 1 = false := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨a,b⟩; funext i; fin_cases i
      · exact a
      · exact b
  have h1 : x = flat 2 true ↔ x 0 = true ∧ x 1 = true := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨a,b⟩; funext i; fin_cases i
      · exact a
      · exact b
  have h2 : interior x ↔ x 0 = false ∧ x 1 = true := by
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i; exact ⟨rfl,rfl⟩
    · rintro ⟨a,b⟩; refine ⟨0,?_⟩; funext i; fin_cases i
      · exact a
      · exact b
  cases t <;> cases e : x 0 <;> cases f : x 1 <;>
    simp [source,renewal,site,single,h0,h1,h2,e,f,isFault,siteFactor]

theorem site_at_zero (t : Bool) (x : Mask 2) (w : ℕ) (hw : w ≤ 4) :
    siteFactor t x 0 (w/4) = (category t x w : ℝ)/4 := by
  unfold siteFactor category
  cases t <;> cases x 0 <;> cases x 1 <;> simp [Nat.cast_sub hw] <;> ring

def terminal (y : Obs) (b : Bool) := terminalEquiv 2 (y.1,b)

def faults (y : Obs) (b : Bool) (x : Path) :=
  ∑ i, (isFault (terminal y b i) (x i)).toNat

def flips (y : Obs) (x : Path) :=
  ∑ j : Fin 2, ∑ i : Fin 2, if diff x j i = y.2 j i then 0 else 1

def degree (y : Obs) (b : Bool) (x : Path) := faults y b x + flips y x

def weight (c p v : ℝ) (y : Obs) (b : Bool) (x : Path) :=
  (∏ i, siteFactor (terminal y b i) (x i) p v) *
  ∏ j : Fin 2, ∏ i : Fin 2, if diff x j i = y.2 j i then 1-c*p else c

theorem factorization (c p v : ℝ) (y : Obs) (b : Bool) (x : Path) :
    history (source 2 p v) (c*p) y b x = p^(degree y b x) * weight c p v y b x := by
  have hi (j i : Fin 2) : (if diff x j i = y.2 j i then 1-c*p else c*p) =
      p^(if diff x j i = y.2 j i then 0 else 1 : ℕ) *
      (if diff x j i = y.2 j i then 1-c*p else c) := by split <;> simp [mul_comm]
  simp only [history,prior,channel,readout,site_exact,hi,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,degree,faults,flips,weight,terminal,pow_add]
  ring

def score (w : ℕ) (y : Obs) (b : Bool) (x : Path) : ℕ :=
  ∏ i, category (terminal y b i) (x i) w

theorem zero_weight (c : ℝ) (w : ℕ) (hw : w ≤ 4) (y : Obs) (b : Bool) (x : Path) :
    weight c 0 (w/4) y b x = (score w y b x : ℝ)/64 * c^(flips y x) := by
  have hi (j i : Fin 2) : (if diff x j i = y.2 j i then 1-c*0 else c) =
      c^(if diff x j i = y.2 j i then 0 else 1 : ℕ) := by split <;> simp
  simp only [weight,site_at_zero _ _ _ hw,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,hi,Finset.prod_pow_eq_pow_sum,score,flips,Nat.cast_prod]
  norm_num

end Plateau

end
end RenewalQEC.Distance
