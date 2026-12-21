import RenewalQEC.DistanceOrders

/-! # Supplement A.6. A pair on sites 0 and 1 at rate p/2 per round

Represent each independent site source by a categorical draw, and
the common pair by a subset of rounds. This avoids an expansion over
any zero-probability words. Both intermediate syndrome checks can flip.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace LinearPair


variable {K : ℕ}


abbrev Time (K : ℕ) := Fin (K+1)
abbrev Read (K : ℕ) := Mask K × Mask K
abbrev Rec (K : ℕ) := (Bool × Bool) × Read K
abbrev Atom (K : ℕ) := Option (Option (Time K))

/-- None is quiet, some none is the doublet, some (some t) a singleton. -/
def state (K : ℕ) : Atom K → Site K
  | none => (flat K false,false)
  | some none => (flat K true,false)
  | some (some t) => (stepMask K t.val,true)

theorem state_inj (hk : 0 < K) : Function.Injective (state K) := by
  rintro (_|_|i) (_|_|j) h <;> simp [state,flat_ne hk,(flat_ne hk).symm] at h ⊢
  have he := congrArg support (congrArg (fun u : Mask K => (u,true)) h)
  simp only at he
  rw [step_support i,step_support j] at he
  simpa using he

def rate (v : ℝ) (t : Time K) := if t = 0 ∨ t = Fin.last K then 1-v else 1

def mass (p v : ℝ) : Atom K → ℝ
  | none => quietMass K p v
  | some none => p*v
  | some (some t) => p*rate v t

theorem single_rate (hk : 0 < K) (p v : ℝ) (t : Time K) :
    source K p v (stepMask K t.val,true) = p*rate v t := by
  by_cases h0 : t = 0
  · have he : stepMask K t.val = flat K true := by subst t; funext i; simp [stepMask,flat]
    rw [he]; simp [source,renewal,site,single,rate,h0]
  by_cases h1 : t = Fin.last K
  · have he : stepMask K t.val = flat K false := by
      subst t; funext i; simp [stepMask,flat,not_le.mpr i.isLt]
    rw [he]; simp [source,renewal,site,single,rate,h1]
  have hi : interior (stepMask K t.val) := by
    have hl : t.val ≠ 0 := fun he => h0 (Fin.ext he)
    have hu : t.val ≠ K := fun he => h1 (Fin.ext he)
    refine ⟨⟨t.val-1,by omega⟩,?_⟩
    simp [Nat.sub_add_cancel (show 1 ≤ t.val by omega)]
  obtain ⟨ha,hb⟩ := interior_not_flat hi hk
  simp [source,renewal,site,single,ha,hb,hi,rate,h0,h1]

theorem atomic_law (hk : 0 < K) (p v : ℝ) (a : Atom K) :
    source K p v (state K a) = mass p v a := by
  rcases a with _|_|t
  · simp [state,mass,quietMass,source,renewal,site]
  · simp [state,mass,source,renewal,site,flat_ne hk]
  · exact single_rate hk _ _ _

theorem exhaustive (hk : 0 < K) (p v : ℝ) (f : Site K → ℝ) :
    (∑ z, source K p v z * f z) = ∑ a, mass p v a * f (state K a) := by
  classical
  let U := Finset.univ.image (state K)
  have h : ∑ z ∈ U, source K p v z * f z = ∑ z, source K p v z * f z := by
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    have h0 : z ≠ (flat K false,false) := fun e =>
      hz (Finset.mem_image.mpr ⟨none,Finset.mem_univ _,e.symm⟩)
    have h1 : z ≠ (flat K true,false) := fun e =>
      hz (Finset.mem_image.mpr ⟨some none,Finset.mem_univ _,e.symm⟩)
    have ht (i : Time K) : z ≠ (stepMask K i.val,true) := fun e =>
      hz (Finset.mem_image.mpr ⟨some (some i),Finset.mem_univ _,e.symm⟩)
    rcases z with ⟨u,_|_⟩
    · simp [source,renewal,site,show u ≠ flat K false from fun h => h0 (by rw [h]),
        show u ≠ flat K true from fun h => h1 (by rw [h])]
    · have ha : u ≠ flat K true := fun e => ht 0 (by rw [e]; rfl)
      have hb : u ≠ flat K false := fun e => ht (Fin.last K) (by
        rw [e]; congr 1; funext i; simp [flat,stepMask,not_le.mpr i.isLt])
      have hi : ¬interior u := by
        rintro ⟨t,rfl⟩
        exact ht ⟨t.val+1,by omega⟩ rfl
      simp [source,renewal,site,single,ha,hb,hi]
  rw [← h,Finset.sum_image (state_inj hk).injOn]
  simp only [atomic_law hk]

abbrev Hist (K : ℕ) := Atom K × Atom K × Atom K × Finset (Time K)

def joint (p v : ℝ) (x : Hist K) :=
  mass p v x.1 * mass p v x.2.1 * mass p v x.2.2.1 *
    ((p/2)^x.2.2.2.card * (1-p/2)^(K+1-x.2.2.2.card))

def pairPath (F : Finset (Time K)) : Site K := (wordEquiv K).symm (subsetWord F)

theorem pair_empty (hk : 0 < K) : pairPath (K := K) ∅ = (flat K false,false) := by
  apply support_injective K
  have he (F : Finset (Time K)) : support (pairPath F) = F := by
    change wordSupport (wordEquiv K ((wordEquiv K).symm (subsetWord F))) = _
    rw [Equiv.apply_symm_apply,wordSupport_subsetWord]
  rw [he,boundary_support hk]; rfl

theorem pair_single (t : Time K) : pairPath {t} = (stepMask K t.val,true) := by
  apply support_injective K
  rw [step_support]
  change wordSupport (wordEquiv K ((wordEquiv K).symm (subsetWord {t}))) = _
  rw [Equiv.apply_symm_apply,wordSupport_subsetWord]

def observe (x : Hist K) : Rec K × Bool :=
  let a := state K x.1
  let b := state K x.2.1
  let c := state K x.2.2.1
  let f := pairPath x.2.2.2
  (((a.2 ^^ b.2, b.2 ^^ c.2 ^^ f.2),
    (mx a.1 b.1,mx (mx b.1 c.1) f.1)),a.2 ^^ f.2)

def emission (q : ℝ) (x : Hist K) (y : Rec K) (d : Bool) :=
  let z := observe x
  if z.2 = d ∧ z.1.1 = y.1 then readout q z.1.2.1 y.2.1 * readout q z.1.2.2 y.2.2 else 0

def table (K : ℕ) (p v q : ℝ) (y : Rec K) (d : Bool) :=
  ∑ x : Hist K, joint p v x * emission q x y d

end LinearPair

end
end RenewalQEC.Distance
