import RenewalQEC.DistanceChain

/-! # F.4. Exact sum over all opposite histories for the path experiment -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def alpha (q : ℝ) := 2*Real.sqrt (q*(1-q))

def bond (β : ℝ) (g : Chain K n) := ∏ j : Fin n, edge β (g j.castSucc) (g j.succ)

theorem bond_factor (β : ℝ) (x g : Chain K n) (j : Fin n) :
    edge β (diff x j) (diff (translate x g) j) = edge β (g j.castSucc) (g j.succ) := by
  rw [diff_sum]
  apply Finset.prod_congr rfl
  intro i _
  have he (a b c : Bool) : (a = (a ^^ (b ^^ c))) ↔ b = c := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [show mx (diff x j) (diff g j) i =
    (diff x j i ^^ (g j.castSucc i ^^ g j.succ i)) from rfl, he]

theorem channel_affinity {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (x g : Chain K n) :
    ∑ y, Real.sqrt (channel q x y * channel q (translate x g) y) = bond (alpha q) g := by
  let f := fun (j : Fin n) y => Real.sqrt (readout q (diff x j) y *
    readout q (diff (translate x g) j) y)
  calc
    _ = ∑ y : Fin n → Mask K, ∏ j, f j (y j) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [channel, channel, ← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun j _ =>
        mul_nonneg (readout_nn hq _ _) (readout_nn hq _ _))]
    _ = _ := by
      rw [← Fintype.prod_sum f]
      exact Finset.prod_congr rfl fun j _ =>
        (readout_edge hq.1 hq.2 _ _).trans (bond_factor _ x g j)

theorem prior_affinity {P Q : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (hq : ∀ z, 0 ≤ Q z)
    (g : Chain K n) :
    ∑ t : Terminal n, ∑ x : Chain K n,
      Real.sqrt (prior P t x * prior Q (fun i => !t i) (translate x g)) =
      ∏ i, oddAffinity P Q (g i) := by
  let f := fun (i : Fin (n+1)) (z : Site K) => Real.sqrt (P z * Q (flipSite (g i) z))
  change _ = ∏ i, ∑ z, f i z
  rw [Fintype.prod_sum f, ← (unpack K n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
  rw [prior, prior, ← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun _ _ =>
    mul_nonneg (hp _) (hq _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : mx (x i) (g i) = mx (g i) (x i) := by funext j; simp [mx, Bool.xor_comm]
  change Real.sqrt (P (x i,t i) * Q (mx (x i) (g i),!t i)) = _
  rw [he]
  rfl

def sumPaths (G : Mask K → ℝ) (β : ℝ) (n : ℕ) :=
  ∑ g : Chain K n, (∏ i, G (g i)) * bond β g

theorem pair_paths {P Q : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (hq : ∀ z, 0 ≤ Q z)
    {q : ℝ} (hr : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    pairMass (history (n := n) P q) (history Q q) =
    sumPaths (oddAffinity P Q) (alpha q) n := by
  let f := fun (s : Fin n → Bool) (y : Fin n → Mask K) (b : Bool) (x g : Chain K n) =>
    Real.sqrt (history P q (s,y) b x * history Q q (s,y) (!b) (translate x g))
  have hf (s : Fin n → Bool) (b : Bool) (x g : Chain K n) :
      ∑ y, f s y b x g =
        Real.sqrt (prior P (terminalEquiv n (s,b)) x *
          prior Q (fun i => !(terminalEquiv n (s,b) i)) (translate x g)) * bond (alpha q) g := by
    rw [← channel_affinity hr x g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold f history
    rw [show terminalEquiv n (s,!b) = _ from funext (terminal_flip s b), mul_mul_mul_comm,
      Real.sqrt_mul (mul_nonneg (prior_nn hp _ _) (prior_nn hq _ _))]
  calc
    _ = ∑ s, ∑ y, ∑ b, ∑ x, ∑ g, f s y b x g := by
      rw [pairMass, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
      exact ((translate x).sum_comp
        (fun z => Real.sqrt (history P q (s,y) b x * history Q q (s,y) (!b) z))).symm
    _ = ∑ g, ∑ s, ∑ b, ∑ x, ∑ y, f s y b x g := by
      rw [Finset.sum_comm (f := fun g s => ∑ b, ∑ x, ∑ y, f s y b x g)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm, Finset.sum_comm (f := fun g b => ∑ x, ∑ y, f s y b x g)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm, Finset.sum_comm (f := fun g x => ∑ y, f s y b x g)]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
      unfold sumPaths
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← prior_affinity hp hq g, ← (terminalEquiv n).sum_comp, Fintype.sum_prod_type]
      simp_rw [hf, Finset.sum_mul]

/-- Peel off the first site. The extra factor is the incoming edge. -/
theorem path_recursion (G : Mask K → ℝ) (β : ℝ) (n : ℕ) (a : Mask K → ℝ) :
    ∑ g : Chain K n, a (g 0) * ((∏ i, G (g i)) * bond β g) =
    ∑ i, a i * (G i * walk (fun u v => edge β u v * G v) n i) := by
  induction n generalizing a with
  | zero =>
    rw [← (Fin.consEquiv (n := 0) (fun _ => Mask K)).sum_comp, Fintype.sum_prod_type]
    simp [bond, walk]
  | succ n ih =>
    rw [← (Fin.consEquiv (n := n+1) (fun _ => Mask K)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht := ih (edge β i)
    simp only [walk, mul_assoc]
    rw [show (∑ j, edge β i j * (G j * walk (fun u v => edge β u v * G v) n j)) = _
      from ht.symm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hb : bond β (n := n+1) (Fin.cons i x) = edge β i (x 0) * bond β x := by
      unfold bond
      rw [Fin.prod_univ_succ]
      simp
    change bond β ((Fin.consEquiv (n := n+1) (fun _ => Mask K)) (i,x)) = _ at hb
    rw [hb, Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    ring

theorem chain_transfer {P Q : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (hq : ∀ z, 0 ≤ Q z)
    {q : ℝ} (hr : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    cross (experiment P q n) (experiment Q q n) ≤ ∑ i, oddAffinity P Q i *
      walk (fun u v => edge (alpha q) u v * oddAffinity P Q v) n i := by
  apply (cross_histories _ _ (history_nn hp hr) (history_nn hq hr)).trans
  rw [pair_paths hp hq hr]
  exact le_of_eq (by simpa [sumPaths] using path_recursion (oddAffinity P Q) (alpha q) n (fun _ => 1))

end
end RenewalQEC.Distance
