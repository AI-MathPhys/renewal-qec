import RenewalQEC.RateTheorem

/-! # G.1 and G.2. Elementary concentration estimates on a finite alphabet -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {μ l : X → ℝ}

def total {n : ℕ} (f : X → ℝ) (x : Fin n → X) := ∑ i, f (x i)

def avg (μ l : X → ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∑ x : Fin n → X, iidMass μ x * f (total l x)

theorem step (μ l : X → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    avg μ l (n+1) f = avg μ l n (fun s => ∑ i, μ i * f (s+l i)) := by
  rw [avg,← (Fin.consEquiv (n := n) (fun _ => X)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change iidMass μ (Fin.cons i x) * f (total l (Fin.cons i x)) = _
  simp [total,iidMass,Fin.prod_univ_succ,Fin.sum_univ_succ,add_comm,mul_left_comm,mul_assoc]

theorem linear (μ l : X → ℝ) (n : ℕ) (f g : ℝ → ℝ) (c : ℝ) :
    avg μ l n (fun s => c*f s + g s) = c*avg μ l n f + avg μ l n g := by
  simp only [avg,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem mono (hp : ∀ i, 0 ≤ μ i) {n : ℕ} {f g : ℝ → ℝ} (h : ∀ s, f s ≤ g s) :
    avg μ l n f ≤ avg μ l n g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun _ _ => hp _)

theorem const (hn : ∑ i, μ i = 1) (l : X → ℝ) (n : ℕ) (a : ℝ) :
    avg μ l n (fun _ => a) = a := by
  unfold avg iidMass
  rw [← sum_mul,← Fintype.prod_sum (fun _ : Fin n => μ)]
  simp [hn]

theorem second (hn : ∑ i, μ i = 1) (hz : ∑ i, μ i*l i = 0) (n : ℕ) :
    avg μ l n (fun s => s^2) = n * (∑ i, μ i*(l i)^2) := by
  induction n with
  | zero => simp [avg,total]
  | succ n ih =>
    have h (s : ℝ) : (∑ i, μ i*(s+l i)^2) = 1*s^2 + ∑ i, μ i*(l i)^2 := by
      simp only [add_sq,mul_add,sum_add_distrib,← sum_mul]
      simp only [show ∀ i, μ i*(2*s*l i) = 2*s*(μ i*l i) from fun i => by ring,
        ← mul_sum,hn,hz]
      ring
    rw [step]
    simp only [h]
    rw [linear μ l n (fun s => s^2) (fun _ => ∑ i, μ i*(l i)^2) 1,ih,const hn]
    push_cast
    ring

/-- Exchangeability in sum form. No probability space or integrability hypotheses. -/
theorem exchange (μ l : X → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    avg μ l (n+1) (fun s => s*f s) =
      ((n:ℝ)+1)*avg μ l n (fun s => ∑ i, μ i*(l i*f (s+l i))) := by
  let g (j : Fin (n+1)) (x : Fin (n+1) → X) := iidMass μ x * (l (x j) * f (total l x))
  have he (j : Fin (n+1)) : ∑ x, g j x = ∑ x, g 0 x := by
    let e := Equiv.swap (0 : Fin (n+1)) j
    let b := Equiv.arrowCongr e (Equiv.refl X)
    rw [← b.sum_comp (g 0)]
    refine sum_congr rfl fun x _ => ?_
    have ha : iidMass μ (b x) = iidMass μ x := e.symm.prod_comp (μ ∘ x)
    have hb : total l (b x) = total l x := e.symm.sum_comp (l ∘ x)
    have hc : b x 0 = x j := by simp [b,e]
    unfold g
    rw [ha,hb,hc]
  have h0 : ∑ x, g 0 x = avg μ l n (fun s => ∑ i, μ i*(l i*f (s+l i))) := by
    rw [← (Fin.consEquiv (n := n) (fun _ => X)).sum_comp,Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change g 0 (Fin.cons i x) = _
    simp [g,total,iidMass,Fin.prod_univ_succ,Fin.sum_univ_succ,add_comm,mul_left_comm,mul_assoc]
  trans ∑ j, ∑ x, g j x
  · rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [g,← mul_sum,← sum_mul,total]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,h0]

theorem centered_exchange (hz : ∑ i, μ i*l i = 0) (n : ℕ) (f : ℝ → ℝ) :
    avg μ l (n+1) (fun s => s*f s) =
      ((n:ℝ)+1)*avg μ l n (fun s => ∑ i, μ i*(l i*(f (s+l i)-f s))) := by
  rw [exchange]
  congr 2
  funext s
  simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul,hz,zero_mul,sub_zero]

end
end RenewalQEC.Distance.SuppG
