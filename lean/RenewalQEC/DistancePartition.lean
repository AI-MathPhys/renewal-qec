import RenewalQEC.DistanceShared

/-! # F.3. Disjoint partition of all losing histories

A nonempty set of interior singletons determines the losing background
uniquely. This includes the constant singleton, which gives the zero record.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


def loseBackground (m k : ℕ) : Bool := decide (k ≤ m)

def interiorLoss (K m : ℕ) (v : Fin (K-1) × Finset (Places m)) :=
  spoke (mid K v.1) (loseBackground m v.2.card) v.2

def indices (K m : ℕ) := (Finset.univ : Finset (Fin (K-1) × Finset (Places m))).filter
  (fun v => 0 < v.2.card)

theorem losing_iff (m k : ℕ) (e : Bool) : Law.wrongSpoke m e k ↔ e = loseBackground m k := by
  cases e <;> simp [Law.wrongSpoke,loseBackground]

theorem index_ne {v : Fin (K-1) × Finset (Places m)} (h : v ∈ indices K m) : v.2.Nonempty :=
  Finset.card_pos.mp (Finset.mem_filter.mp h).2

theorem index_recover (v : Fin (K-1) × Finset (Places m)) :
    oddSet (interiorLoss K m v) = v.2 := by
  ext i
  by_cases hi : i ∈ v.2 <;> simp [oddSet,interiorLoss,spoke,hi]

theorem interiorLoss_inj (K m : ℕ) : Set.InjOn (interiorLoss K m) ↑(indices K m) := by
  intro v hv w _ he
  have hs := congrArg oddSet he
  rw [index_recover,index_recover] at hs
  obtain ⟨i,hi⟩ := index_ne hv
  have ht := congrFun he i
  simp [interiorLoss,spoke,hi,show i ∈ w.2 from hs ▸ hi] at ht
  exact Prod.ext (mid_injective _ ht) hs

theorem index_not_edge (hk : 0 < K) {v : Fin (K-1) × Finset (Places m)}
    (hv : v ∈ indices K m) : ¬ OnEdge (interiorLoss K m v) := by
  obtain ⟨i,hi⟩ := index_ne hv
  intro h
  obtain ⟨t,ht⟩ := h i
  obtain ⟨h1,h2⟩ := interior_not_flat (show interior (mid K v.1) from ⟨_,rfl⟩) hk
  cases t <;> simp [interiorLoss,spoke,hi,h1,h2] at ht

namespace Law
variable (P Q : Law K m p)

def loss (g : Row K m → Bool) (x : Pattern K m) :=
  if g (clean x) = label x then 0 else iidMass P.prob x

theorem loss_nn (g : Row K m → Bool) (x : Pattern K m) : 0 ≤ P.loss g x := by
  unfold loss; split
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => P.prob_nn _

def boundaryLoss (g : Row K m → Bool) := ∑ z, P.loss g (boundaryHist K z)

theorem partition_loss :
    risk P.tab (deterministicDecoder Q.opt) =
    P.boundaryLoss Q.opt + ∑ v ∈ indices K m, P.loss Q.opt (interiorLoss K m v) := by
  classical
  let E := Finset.univ.image (boundaryHist (m := m) K)
  let I := (indices K m).image (interiorLoss K m)
  have hd : Disjoint E I := by
    rw [Finset.disjoint_left]
    intro x he hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp he
    exact index_not_edge P.posK hv ((onEdge_iff _).mpr ⟨z,hz.symm⟩)
  have hu : (∑ x ∈ E ∪ I, P.loss Q.opt x) = ∑ x, P.loss Q.opt x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    by_contra hn
    unfold loss at hn
    split at hn
    · contradiction
    · rename_i he
      have hl := (P.mass_pos x).mp (lt_of_le_of_ne
        (Finset.prod_nonneg fun _ _ => P.prob_nn _) (Ne.symm hn))
      apply hx
      rw [Finset.mem_union]
      rcases orbit_cases P.posK hl (Q.opt_can hl he) with h|⟨u,e,R,hi,hr,ht,rfl⟩
      · obtain ⟨z,rfl⟩ := (onEdge_iff _).mp h
        exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ z))
      · have hw := (losing_iff _ _ _).mp ((Q.spoke_error hi hr ht).mp he)
        obtain ⟨j,rfl⟩ := hi
        subst e
        exact Or.inr (Finset.mem_image.mpr ⟨(j,R),Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,Finset.card_pos.mpr hr⟩,rfl⟩)
  rw [tab,decision_sum]
  change (∑ x, P.loss Q.opt x) = _
  rw [← hu,Finset.sum_union hd,Finset.sum_image (boundary_inj P.posK).injOn,
    Finset.sum_image (interiorLoss_inj K m)]
  rfl

theorem index_loss {v : Fin (K-1) × Finset (Places m)} (hv : v ∈ indices K m) :
    P.loss Q.opt (interiorLoss K m v) =
    p^v.2.card * P.even (loseBackground m v.2.card)^(2*m+1-v.2.card) := by
  have ht : v.2 = Finset.univ → loseBackground m v.2.card = false := by
    intro h; simp [h,loseBackground]; omega
  have hi : interior (mid K v.1) := ⟨_,rfl⟩
  have hw := (Q.spoke_error hi (index_ne hv) ht).mpr ((losing_iff _ _ _).mpr rfl)
  rw [loss,interiorLoss,if_neg hw,iidMass,spoke_prod,P.prob_single hi,P.prob_even]

end Law

end
end RenewalQEC.Distance
