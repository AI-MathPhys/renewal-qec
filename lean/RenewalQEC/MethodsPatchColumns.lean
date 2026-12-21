import RenewalQEC.MethodsPatchRecord

/-! # F.2. The column parity constraint and the distance of the rotated patch -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Patch

variable {m K : ℕ}

def stripe (x : Point m → Bool) (j : Fin (2*m)) (i : Side m) :=
  paritySign (x (i,j.castSucc)) * paritySign (x (i,j.succ))

def column (x : Point m → Bool) (j : Side m) := ∏ i, paritySign (x (i,j))

def rows (m : ℕ) : Fin m × Fin 2 ≃ Fin (2*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

theorem at_rows (i : Fin m) (a : Fin 2) : (rows m (i,a)).val = a.val + 2*i.val := rfl

theorem even (x : Point m → Bool) (i j : Fin m) :
    selected x (finProdFinEquiv (i,j)) =
      ∏ a : Fin 2, stripe x (rows m (j,0)) (rows m (i,a)).castSucc := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  unfold selected
  rw [← e.prod_comp,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_two]
  have ht : tile m (finProdFinEquiv (i,j),e (a,0)) =
      ((rows m (i,a)).castSucc,(rows m (j,0)).castSucc) := by
    simp [tile,e,checkerboard,Fin.ext_iff,at_rows]
    omega
  have ht1 : tile m (finProdFinEquiv (i,j),e (a,1)) =
      ((rows m (i,a)).castSucc,(rows m (j,0)).succ) := by
    simp [tile,e,checkerboard,Fin.ext_iff,at_rows]
    omega
  rw [ht,ht1]
  rfl

theorem odd (x : Point m → Bool) (i j : Fin m) :
    other x (.inl (i,j)) =
      ∏ a : Fin 2, stripe x (rows m (j,1)) (rows m (i,a)).succ := by
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_two]
  have ht0 : corner m (i,j) a 0 = ((rows m (i,a)).succ,(rows m (j,1)).castSucc) := by
    simp [corner,Fin.ext_iff,at_rows]
    omega
  have ht1 : corner m (i,j) a 1 = ((rows m (i,a)).succ,(rows m (j,1)).succ) := by
    simp [corner,Fin.ext_iff,at_rows]
    omega
  rw [ht0,ht1]
  rfl

theorem rim (x : Point m → Bool) (j : Fin (2*m)) :
    other x (.inr j) = stripe x j (if j.val % 2 = 0 then Fin.last _ else 0) := by
  simp only [other,Fin.prod_univ_two,edge,stripe]
  rfl

theorem check_product {x : Point m → Bool} (hx : ∀ s, parity x s = 1) (j : Fin (2*m)) :
    ∏ i, stripe x j i = 1 := by
  have h : other x (.inr j) = 1 := hx (.inr (.inr j))
  rw [rim] at h
  obtain ⟨⟨b,k⟩,rfl⟩ := (rows m).surjective j
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · have he : (rows m (b,0)).val % 2 = 0 := by rw [at_rows]; omega
    rw [if_pos he] at h
    rw [Fin.prod_univ_castSucc,h,mul_one,← (rows m).prod_comp,Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun i _ => ?_
    exact (even x i b).symm.trans (hx (.inl (finProdFinEquiv (i,b))))
  · have he : (rows m (b,1)).val % 2 ≠ 0 := by rw [at_rows]; omega
    rw [if_neg he] at h
    rw [Fin.prod_univ_succ,h,one_mul,← (rows m).prod_comp,Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun i _ => ?_
    exact (odd x i b).symm.trans (hx (.inr (.inl (i,b))))

theorem columns {x : Point m → Bool} (hx : ∀ s, parity x s = 1) (j : Side m) :
    column x j = logical x := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have h : column x j.castSucc * column x j.succ = 1 := by
      simpa only [stripe,column,Finset.prod_mul_distrib] using check_product hx j
    have hu : column x j.castSucc ^ 2 = 1 := norm (fun i => x (i,j.castSucc))
    rw [sq] at hu
    calc column x j.succ = 1 * column x j.succ := (one_mul _).symm
      _ = column x j.castSucc := by rw [← hu,mul_assoc,h,mul_one]
      _ = logical x := ih

end Patch

end
end RenewalQEC.Methods
