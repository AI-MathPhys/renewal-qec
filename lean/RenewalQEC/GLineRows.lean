import RenewalQEC.GLineResult

/-! # G.4. Site row vectors and normalization of the observable line experiment -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


def rows (p v : ℝ) (x : Bool) : Fin 3 → ℝ :=
  if x then ![p*(1-v),p,p*(1-v)] else ![1-3*p+p*v,0,p*v]

def masks : Fin 3 → Mask 2 := ![flat 2 false,stepMask 2 1,flat 2 true]

theorem source_rows (p v : ℝ) (x : Bool) (i : Fin 3) :
    source 2 p v (masks i,x) = rows p v x i := by
  have h := interior_first (by decide : 2 ≤ 2)
  obtain ⟨a,b⟩ := interior_not_flat h (by decide)
  cases x <;> fin_cases i <;>
    simp [rows,masks,source,renewal,site,single,h,a,b,flat_ne (by decide : 0 < 2)]
  ring

theorem read_rows (p v r : ℝ) (x : Bool) (i : Fin 3) :
    measured p v r (masks i,x) = (1-r)*rows p v x i + r*rows p v (!x) i := by
  simp [measured,source_rows]

theorem missing_mask (p v r : ℝ) (x : Bool) (u : Mask 2) (hu : u ∉ Set.range masks) :
    measured p v r (u,x) = 0 := by
  have ha : u ≠ flat 2 false := fun h => hu ⟨0,h.symm⟩
  have hb : u ≠ flat 2 true := fun h => hu ⟨2,h.symm⟩
  have hc : ¬interior u := by
    rintro ⟨i,rfl⟩
    fin_cases i
    exact hu ⟨1,rfl⟩
  simp [measured,source,renewal,site,single,ha,hb,hc]

theorem edge_one (q : ℝ) (u w : Mask 2) : ∑ y, edge q y u w = 1 := by
  have he (a b : Bool) : ∑ x : Bool, bern q (x ^^ a ^^ b) = 1 := by
    cases a <;> cases b <;> simp [bern]
  unfold edge
  rw [← Fintype.prod_sum (fun j : Fin 2 => fun x : Bool => bern q (x ^^ u j ^^ w j))]
  simp only [he,prod_const_one]

theorem joint_one (n : ℕ) (v q r : ℝ) : ∑ z : Record n, joint v q r z = 1 := by
  unfold joint
  rw [sum_comm]
  have he (h : Hidden (n+1)) :
      ∑ y : Fin n → Mask 2, ∏ i : Fin n, edge q (y i) (h i.castSucc) (h i.succ) = 1 := by
    rw [← Fintype.prod_sum (fun i : Fin n => fun y => edge q y (h i.castSucc) (h i.succ))]
    simp [edge_one]
  have hs (h : Hidden (n+1)) : (∑ x : Fin (n+1) → Bool, ∏ i, measured 0.03 v r (h i,x i)) =
      ∏ i, ∑ b, measured 0.03 v r (h i,b) :=
    (Fintype.prod_sum (fun i => fun b => measured 0.03 v r (h i,b))).symm
  simp only [Fintype.sum_prod_type,← mul_sum,he,mul_one,hs]
  rw [← Fintype.prod_sum (fun _ : Fin (n+1) => fun u => ∑ b, measured 0.03 v r (u,b))]
  have hm := measured_one 0.03 v r
  rw [Fintype.sum_prod_type] at hm
  simp only [hm,prod_const_one]

end
end RenewalQEC.Distance.Surface.Line
