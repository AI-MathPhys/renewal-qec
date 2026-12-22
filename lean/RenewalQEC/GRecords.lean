import RenewalQEC.GExperiment

/-! # G.3. Extracting independent probes from complete syndrome records

First split the flat fault table into independent records. Within each
record use disjoint consecutive pairs, discarding the final unmatched site. -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology
variable {X : Type} [Fintype X] {K m : ℕ} {p : ℝ} {V : Set ℝ}

def layout (m n : ℕ) : Fin n × Fin m ≃ Fin (m*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

def rowsOf (m n : ℕ) (x : Fin (m*n) → X) (i : Fin n) (j : Fin m) :=
  x (layout m n (i,j))

theorem rows_observed (A : ℝ → X → ℝ) (m n : ℕ) :
    Observes (samples A (m*n)) (samples (samples A m) n) (rowsOf m n) := by
  let e : (Fin (m*n) → X) ≃ (Fin n → Fin m → X) :=
    (Equiv.arrowCongr (layout m n).symm (Equiv.refl X)).trans (Equiv.curry _ _ _)
  intro v g
  rw [← e.sum_comp (fun x => samples (samples A m) n v x*g x)]
  refine sum_congr rfl fun x _ => congrArg (· * g (rowsOf m n x)) ?_
  change (∏ i, A v (x i)) = ∏ i, ∏ j, A v (x (layout m n (i,j)))
  rw [← (layout m n).prod_comp (fun i => A v (x i)),Fintype.prod_prod_type]

theorem drop_last (A : ℝ → X → ℝ) (hn : ∀ v, ∑ i, A v i = 1) (m : ℕ) :
    Observes (samples A (m+1)) (samples A m) (fun x i => x i.castSucc) := by
  intro v g
  rw [← (Fin.snocEquiv (n := m) (fun _ => X)).sum_comp,Fintype.sum_prod_type]
  rw [sum_comm]
  change (∑ z : Fin m → X, ∑ a : X, iidMass (A v) (Fin.snoc (α := fun _ => X) z a)*
    g (fun i => Fin.snoc (α := fun _ => X) z a i.castSucc)) = _
  refine sum_congr rfl fun z _ => ?_
  simp only [iidMass,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,← sum_mul,← mul_sum,
    hn,mul_one]
  rfl

def unequal (b : Boundary) := b.1 ^^ b.2
def mark (hk : 0 < K) (x : Fin 2 → Site K) :=
  unequal (ends hk (x 0)) ^^ unequal (ends hk (x 1))

theorem mark_law (hk : 0 < K) (p : ℝ) :
    Observes (samples (source K p) 2) (probes p) (mark hk) := by
  intro v g
  let t := fun b => paritySign (unequal b)
  have h1 (x : Fin 2 → Site K) : g (mark hk x) =
      ((g false+g true)+(g false-g true)*(∏ i, t (ends hk (x i))))/2 := by
    rw [Fin.prod_univ_two]
    dsimp only [t,mark]
    cases unequal (ends hk (x 0)) <;> cases unequal (ends hk (x 1)) <;> norm_num [paritySign] <;> ring
  have h2 : (∑ x : Fin 2 → Site K, iidMass (source K p v) x*
      (∏ i, t (ends hk (x i)))) = (1-4*p*(1-v))^2 := by
    simp only [iidMass,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun _ : Fin 2 => fun a => source K p v a*t (ends hk a))]
    simp only [endpoint_law hk,prod_const,card_univ,Fintype.card_fin]
    norm_num [t,unequal,paritySign]
    ring
  simp only [h1,samples,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,← sum_mul,
    mul_left_comm (iidMass _ _) (g false-g true),← mul_sum,h2,iid_one (source_one hk p v)]
  simp [probes,probe,bern]
  ring

def recordLaw (K m : ℕ) (p : ℝ) :=
  observed (samples (source K p) (2*m+1)) (clean (n := 2*m))

theorem pair_xor : ∀ a b c d e f g : Bool,
    (((a ^^ b) ^^ (c ^^ d)) ^^ ((g ^^ e) ^^ (g ^^ f))) =
      ((a ^^ (c ^^ e)) ^^ (b ^^ (d ^^ f))) := by decide

theorem syndrome_probes (hk : 0 < K) (m : ℕ) (p : ℝ) :
    ∃ obs : Row K m → Fin m → Bool, Observes (recordLaw K m p) (samples (probes p) m) obs := by
  let e := layout 2 m
  let a : Fin m → Fin (2*m) := fun i => e (i,0)
  let t : Row K m → Fin (2*m+1) → Bool := fun y i =>
    Fin.cases false (fun j => y.1 j) i
  let obs := fun (y : Row K m) (i : Fin m) =>
    (y.2 (a i) ⟨0,hk⟩ ^^ y.2 (a i) ⟨K-1,by omega⟩) ^^
      (t y (a i).castSucc ^^ t y (a i).succ)
  have ht (x : Pattern K m) (i : Fin (2*m+1)) : t (clean x) i = ((x 0).2 ^^ (x i).2) := by
    cases i using Fin.cases <;> simp [t,clean,terminalEquiv]
  have he (x : Pattern K m) : obs (clean x) = mark hk ∘ rowsOf 2 m
      (fun i => x i.castSucc) := by
    funext i
    have h0 : (a i).castSucc = (e (i,0)).castSucc := rfl
    have h1 : (a i).succ = (e (i,1)).castSucc := by
      apply Fin.ext
      change (0+2*i.val)+1=1+2*i.val
      omega
    simp only [obs,ht]
    simp only [mark,unequal,ends,clean,diff,mx,Function.comp_apply,rowsOf]
    rw [h0,h1]
    exact pair_xor _ _ _ _ _ _ _
  refine ⟨obs,?_⟩
  have hobs := ((drop_last (source K p) (source_one hk p) (2*m)).trans
    (rows_observed (source K p) 2 m)).trans ((mark_law hk p).sample m)
  intro v g
  unfold recordLaw
  rw [← observes_map (samples (source K p) (2*m+1)) (clean (n := 2*m)) v (fun y => g (obs y))]
  simp only [he]
  exact hobs v g

end
end RenewalQEC.Distance.Interval
