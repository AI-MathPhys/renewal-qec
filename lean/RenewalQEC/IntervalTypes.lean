import RenewalQEC.IntervalUpper

/-! # Exact three-binomial expansion of the endpoint alphabet -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset

/-- In the order 00, 10, 11, 01, the first endpoint flip interchanges
the entries of each pair. -/
abbrev Counts := ℕ × ℕ × ℕ × ℕ

def count {n : ℕ} (z : Fin n → Boundary) (a : Boundary) : ℕ :=
  ∑ i, if z i = a then 1 else 0

def hist {n : ℕ} (z : Fin n → Boundary) : Counts :=
  (count z (false,false),count z (true,false),count z (true,true),count z (false,true))

def split (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), (n.choose i:ℝ) * f i (n-i)

theorem split_step (n : ℕ) (f : ℕ → ℕ → ℝ) :
    split (n+1) f = split n (fun a b => f a (b+1)) + split n (fun a b => f (a+1) b) := by
  unfold split
  rw [sum_choose_succ_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega]

def block (k j : ℕ) (f : Counts → ℝ) :=
  split k fun a b => split j fun c d => f (a,b,c,d)

def quadSum (n : ℕ) (f : Counts → ℝ) := split n fun k j => block k j f

theorem split_add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    split n (fun a b => f a b + g a b) = split n f + split n g := by
  simp only [split,mul_add,sum_add_distrib]

theorem block_succ (j k : ℕ) (f : Counts → ℝ) :
    block (k+1) j f = block k j (fun r => f (r.1+1,r.2)) +
      block k j (fun r => f (r.1,r.2.1+1,r.2.2)) ∧
    block k (j+1) f = block k j (fun r => f (r.1,r.2.1,r.2.2.1+1,r.2.2.2)) +
      block k j (fun r => f (r.1,r.2.1,r.2.2.1,r.2.2.2+1)) := by
  constructor
  · unfold block
    rw [split_step,add_comm]
  · unfold block
    simp only [split_step,split_add]
    rw [add_comm]

def bump (x : Boundary) (r : Counts) : Counts :=
  match x with
  | (false,false) => (r.1+1,r.2)
  | (true,false) => (r.1,r.2.1+1,r.2.2)
  | (true,true) => (r.1,r.2.1,r.2.2.1+1,r.2.2.2)
  | (false,true) => (r.1,r.2.1,r.2.2.1,r.2.2.2+1)

theorem bump_hist {n : ℕ} (x : Boundary) (z : Fin n → Boundary) :
    hist (Fin.cons x z : Fin (n+1) → Boundary) = bump x (hist z) := by
  have h (a : Boundary) : count (Fin.cons x z : Fin (n+1) → Boundary) a =
      (if x = a then 1 else 0) + count z a := by
    unfold count
    rw [Fin.sum_univ_succ]
    simp
  rcases x with ⟨_|_,_|_⟩ <;> simp [hist,h,bump,add_comm]

theorem count_expansion (n : ℕ) (f : Counts → ℝ) :
    (∑ z : Fin n → Boundary, f (hist z)) = quadSum n f := by
  induction n generalizing f with
  | zero => simp [hist,count,quadSum,block,split]
  | succ n ih =>
    rw [← (Fin.consEquiv (n := n) (fun _ => Boundary)).sum_comp,Fintype.sum_prod_type]
    change (∑ x : Boundary, ∑ z : Fin n → Boundary, f (hist (Fin.cons x z))) = _
    simp only [bump_hist]
    have hr (x : Boundary) := ih (fun r => f (bump x r))
    simp only [hr]
    rw [quadSum,split_step]
    simp only [(block_succ _ _ f).1,
      (block_succ _ _ f).2,
      split_add,Fintype.sum_prod_type,Fintype.sum_bool,bump,quadSum]
    ring

def mon (r : Counts) (a b c d : ℝ) :=
  a^r.1 * b^r.2.1 * c^r.2.2.1 * d^r.2.2.2

theorem mon_prod {n : ℕ} (z : Fin n → Boundary) (f : Boundary → ℝ) :
    (∏ i, f (z i)) = mon (hist z) (f (false,false)) (f (true,false))
      (f (true,true)) (f (false,true)) := by
  induction n with
  | zero => simp [mon,hist,count]
  | succ n ih =>
    rw [← Fin.cons_self_tail z,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,bump_hist,ih]
    generalize z 0 = a
    rcases a with ⟨_|_,_|_⟩ <;> simp [bump,mon,pow_succ] <;> ring

end
end RenewalQEC.Distance.Interval
