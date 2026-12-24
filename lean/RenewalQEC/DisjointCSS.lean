import RenewalQEC.MethodsPatchLimits
import RenewalQEC.CSSNonIdentifiability
import RenewalQEC.NoisySyndromeCSS

/- Proposition S3. A binary CSS check table is indexed by the
   chosen checks plus the others. The label is the terminal support modulo
   X stabilizers, represented by its entire coset. Since the observed terminal
   syndrome is ideal, this labels the logical alternatives in each record.
   No code-specific record identities are assumed. -/
namespace RenewalQEC.DisjointCSS
noncomputable section
open Distance Finset
open scoped Classical
variable {n M w b K d : ℕ}
abbrev Row (M b : ℕ) := Fin M ⊕ Fin b
abbrev Word (n : ℕ) := Finset (Fin n)
abbrev Noise (M b K : ℕ) := (Row M b × Fin K) → Bool
abbrev Trial (n M b K : ℕ) := Raw K M (Fin n) (Noise M b K)
abbrev Record (M b K : ℕ) := Option (Fin K) → Row M b → Bool

def enumerate (s : Word n) (h : s.card = w) : Fin w ≃ ↥s :=
  (Fintype.equivFinOfCardEq (show Fintype.card ↥s = w by simp [h])).symm

def position (s : Word n) (h : s.card = w) (i : Fin w) := (enumerate s h i).val

theorem pos_inj (s : Word n) (h : s.card = w) : Function.Injective (position s h) :=
  fun _ _ he => (enumerate s h).injective (Subtype.ext he)

theorem pos_range (s : Word n) (h : s.card = w) (i : Fin n) :
    i ∈ Set.range (position s h) ↔ i ∈ s := by
  constructor
  · rintro ⟨j,rfl⟩
    exact (enumerate s h j).property
  · intro hi
    obtain ⟨j,hj⟩ := (enumerate s h).surjective ⟨i,hi⟩
    exact ⟨j,congrArg Subtype.val hj⟩

structure Checks (n M w b : ℕ) where
  H : Row M b → Word n
  size : ∀ j, (H (.inl j)).card = w
  apart : ∀ i j, i ≠ j → Disjoint (H (.inl i)) (H (.inl j))

variable (C : Checks n M w b)

def tile (x : Fin M × Fin w) := position (C.H (.inl x.1)) (C.size x.1) x.2

theorem disjoint : Function.Injective (tile C) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have h : i = j := by
    by_contra hn
    apply Finset.disjoint_left.mp (C.apart i j hn)
      (show tile C (i,u) ∈ C.H (.inl i) from (enumerate _ (C.size i) u).property)
    rw [he]
    exact (enumerate _ (C.size j) v).property
  subst j
  exact Prod.ext rfl (pos_inj _ (C.size i) he)

def syndrome (e : Word n) := fun j => decide ((e ∩ C.H j).card % 2 = 1)

def mask (x : Fin n → Site K) (t : Option (Fin K)) : Word n :=
  univ.filter (fun i => Methods.Patch.cumulative (x i) t = true)

def noise (z : (Fin M → Boundary) × Noise M b K) : Option (Fin K) → Row M b → Bool
  | none, _ => false
  | some t, .inl j =>
    if t.val = 0 then (z.1 j).1 else
    if t.val = K-1 then (z.1 j).2 else z.2 (.inl j,t)
  | some t, .inr j => z.2 (.inr j,t)

def observed (z : Trial n M b K) : Record M b K :=
  fun t j => syndrome C (mask z.1 t) j ^^ noise z.2 t j

def weight (q : ℝ) (z : Noise M b K) := ∏ a, bern q (z a)

theorem normalized (q : ℝ) : ∑ z : Noise M b K, weight q z = 1 := by
  have h : ∑ b, bern q b = 1 := by simp [bern]
  unfold weight
  rw [← Fintype.prod_sum (fun _ => bern q)]
  simp only [h,Finset.prod_const_one]

theorem nonneg {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (z : Noise M b K) :
    0 ≤ weight q z := by
  apply Finset.prod_nonneg
  intro a _
  unfold bern
  split
  · exact hq.1
  · exact sub_nonneg.mpr hq.2

theorem signs (x : Fin n → Site K) (t : Option (Fin K)) (j : Fin M) :
    paritySign (syndrome C (mask x t) (.inl j)) =
    ∏ i, paritySign (Methods.Patch.cumulative (x (tile C (j,i))) t) := by
  let S := C.H (.inl j)
  let E := mask x t
  let f (i : Fin n) := paritySign (Methods.Patch.cumulative (x i) t)
  have hs : (∏ i ∈ S, f i) = (-1:ℝ)^(E ∩ S).card := by
    have he : E ∩ S = S.filter (fun i => Methods.Patch.cumulative (x i) t = true) := by
      ext i
      simp [E,mask,and_comm]
    rw [he,← Finset.prod_const,Finset.prod_filter]
    rfl
  have hp : paritySign (decide ((E ∩ S).card % 2 = 1)) = (-1:ℝ)^(E ∩ S).card := by
    generalize (E ∩ S).card = m
    rcases Nat.mod_two_eq_zero_or_one m with hm|hm
    · rw [show m = 2*(m/2) by omega,pow_mul]
      simp [paritySign]
    · rw [show m = 2*(m/2)+1 by omega,pow_succ,pow_mul]
      simp [paritySign]
  change paritySign (decide ((E ∩ S).card % 2 = 1)) =
    ∏ i, f ((enumerate S (C.size j) i).val)
  rw [hp,← hs,← Finset.prod_attach S f]
  exact ((enumerate S (C.size j)).prod_comp (fun u => f u.val)).symm

def detect (hk : 2 ≤ K) (y : Record M b K) (j : Fin M) :=
  decide (paritySign (y (some ⟨0,by omega⟩) (.inl j)) = -1 ∧
    paritySign (y (some ⟨K-1,by omega⟩) (.inl j)) * paritySign (y none (.inl j)) = -1)

def checkSites := Methods.Patch.extend (tile C) (disjoint C)

theorem view (hk : 2 ≤ K) (z : Trial n M b K) (j : Fin M) :
    detect hk (observed C z) j =
      hit (by omega : 0 < K) (fun i => z.1 (checkSites C (.inl (j,i))),z.2.1 j) := by
  have ht : K-1 ≠ 0 := by omega
  simp only [detect,observed,paritySign_xor,signs,hit,blockSign,ends,checkSites,
    Methods.Patch.left,noise,if_true,if_neg ht,Methods.Patch.cumulative,Finset.prod_mul_distrib]
  have h : paritySign false = 1 := rfl
  rw [h,mul_one]
  rw [mul_right_comm _ (paritySign (z.2.1 j).2)]

-- An X logical is undetectable but is not an X stabilizer. Its weight need
-- not be minimal here. A minimum-weight choice gives the distance bound.
structure Logical (C : Checks n M w b) (d : ℕ) where
  supp : Word n
  S : Finset (Word n)
  unit : ∅ ∈ S
  wt : supp.card = d
  even : ∀ j, (supp ∩ C.H j).card % 2 = 0
  nontrivial : supp ∉ S

variable {C} (L : Logical C d)

def support := Methods.Patch.extend (position L.supp L.wt) (pos_inj L.supp L.wt)
abbrev Exterior := Methods.Patch.Outside (position L.supp L.wt)
def data (a : Site K) (x : Exterior L → Site K) := joinData (support L) (fun _ => a) x
def coset (e : Word n) := L.S.image (fun f => symmDiff e f)
def label (z : Trial n M b K) := coset L (mask z.1 none)

theorem pulse_mask (x : Exterior L → Site K) (t : Option (Fin K)) :
    mask (data L (pulse K) x) t =
    symmDiff (mask (data L (quiet K) x) t)
      (if Methods.Patch.cumulative (pulse K) t then L.supp else ∅) := by
  have ht : Methods.Patch.cumulative (quiet K) t = false := by
    cases t <;> rfl
  ext i
  obtain ⟨j,rfl⟩ := (support L).surjective i
  cases j with
  | inl j =>
    have hs : support L (.inl j) ∈ L.supp := (enumerate _ L.wt j).property
    cases h : Methods.Patch.cumulative (pulse K) t <;>
      simp [mask,data,join_left,ht,h,Finset.mem_symmDiff,hs]
  | inr j =>
    have hn : support L (.inr j) ∉ L.supp := by
      change j.val ∉ L.supp
      exact fun h => j.property ((pos_range _ L.wt _).mpr h)
    cases h : Methods.Patch.cumulative (pulse K) t <;>
      simp [mask,data,join_right,Finset.mem_symmDiff,hn]

theorem same (x : Exterior L → Site K) (y : (Fin M → Boundary) × Noise M b K) :
    observed C (data L (quiet K) x,y) = observed C (data L (pulse K) x,y) := by
  funext t j
  simp only [observed,syndrome,pulse_mask]
  cases h : Methods.Patch.cumulative (pulse K) t
  · simp [symmDiff_empty_right]
  · simp only [if_true,symmDiff_inter_distrib_right,card_symmDiff_mod_two]
    rw [Nat.add_mod _ (L.supp ∩ C.H j).card 2,L.even j,Nat.add_zero,Nat.mod_mod]

theorem opposite (x : Exterior L → Site K) (y : (Fin M → Boundary) × Noise M b K) :
    label L (data L (quiet K) x,y) ≠ label L (data L (pulse K) x,y) := by
  let E := mask (data L (quiet K) x) none
  have hp : Methods.Patch.cumulative (pulse K) none = true := rfl
  simp only [label,pulse_mask,hp,if_true]
  intro he
  have he' : symmDiff E L.supp ∈ coset L E := by
    change coset L E = coset L (symmDiff E L.supp) at he
    rw [he]
    exact Finset.mem_image.mpr ⟨∅,L.unit,symmDiff_empty_right _⟩
  obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp he'
  have eq' := congrArg (symmDiff E) eq
  rw [symmDiff_symmDiff_cancel_left,symmDiff_symmDiff_cancel_left] at eq'
  exact L.nontrivial (eq' ▸ hs)

def geometry (hk : 2 ≤ K) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) : Geometry K M w d where
  I := Fin n
  Y := Record M b K
  L := Finset (Word n)
  U := Noise M b K
  V := Methods.Patch.Outside (tile C)
  W := Exterior L
  N := weight q
  nn := nonneg hq
  norm := normalized q
  e := checkSites C
  g := support L
  r := observed C
  l := label L
  obs := detect hk
  view := fun _ => view C hk
  same := same L
  opp := opposite L

theorem bound (hk : 2 ≤ K) (hd : 0 < d) {p q : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ GeoRisk (geometry L hk hq) p q ∧
    GeoRisk (geometry L hk hq) p q ≤
      affinity (endpoint w p q p) (endpoint w p q (3/4)) ^ M / (floorBase K p)^d :=
  spatial_bound hk hd hp hr hq (nonneg hq) (normalized q)
    (checkSites C) (support L) (observed C) (label L) (detect hk)
    (view C hk) (same L) (opposite L)

-- The full code-family limit. Data and number of unselected checks can vary.
open Filter Topology in
theorem family (hk : 2 ≤ K) (hw : 0 < w) {p q : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) (h0 : 0 ≤ q) (hq : q < 1/2)
    {N M B : ℕ → ℕ} (F : ∀ d, 0 < d → Checks (N d) (M d) w (B d))
    (J : ∀ d hd, Logical (F d hd) d)
    (grow : ∀ c : ℕ, ∀ᶠ d in atTop, c*d ≤ M d) :
    Tendsto (fun d => if hd : 0 < d then
      GeoRisk (geometry (J d hd) hk ⟨h0,by linarith⟩) p q else 0) atTop (𝓝 0) :=
  (Distance.S5 hk hw hp hr h0 hq
    (fun d hd => geometry (J d hd) hk ⟨h0,by linarith⟩)).2 grow

-- Specialize from the repository CSSCode. The permutation lists the selected
-- checks first. No hypothesis on observed records or logical labels is needed.
variable {r : ℕ} (A : CSSCode n r) (rows : Row M b ≃ Fin r)
    (hw : ∀ j, (A.checkZ (rows (.inl j))).card = w)
    (hd : ∀ i j, i ≠ j → Disjoint (A.checkZ (rows (.inl i))) (A.checkZ (rows (.inl j))))

def checksOfCode : Checks n M w b where
  H j := A.checkZ (rows j)
  size := hw
  apart := hd

def logicalOfCode : Logical (checksOfCode A rows hw hd) A.distX where
  supp := A.minLogical
  S := A.stabX
  unit := A.empty_mem_stabX
  wt := A.minLogical_card
  even j := A.minLogical_inKer (rows j)
  nontrivial := A.minLogical_not_mem_stabX

-- A fixed terminal correction in a common syndrome fibre. The use of the
-- whole coset as a label induces exactly the repository logical equivalence.
theorem labels_iff (e f a : Word n) (he : A.inKer (symmDiff e a))
    (hf : A.inKer (symmDiff f a)) :
    coset (logicalOfCode A rows hw hd) e = coset (logicalOfCode A rows hw hd) f ↔
    A.classOf (symmDiff e a) he = A.classOf (symmDiff f a) hf := by
  rw [A.classOf_eq_iff he hf,symmDiff_cancel_right_both]
  change A.stabX.image (fun u => symmDiff e u) =
    A.stabX.image (fun u => symmDiff f u) ↔ _
  constructor
  · intro eq
    have hm : f ∈ A.stabX.image (fun u => symmDiff e u) := by
      rw [eq]
      exact mem_image.mpr ⟨∅,A.empty_mem_stabX,symmDiff_empty_right _⟩
    obtain ⟨s,hs,h⟩ := mem_image.mp hm
    rw [← h,symmDiff_symmDiff_cancel_left]
    exact hs
  · intro hs
    have step : ∀ u v : Word n, symmDiff u v ∈ A.stabX →
        A.stabX.image (fun x => symmDiff u x) ⊆ A.stabX.image (fun x => symmDiff v x) := by
      intro u v huv z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [symmDiff_comm] at huv
      exact mem_image.mpr ⟨_,A.symmDiff_mem_stabX _ huv _ hx,by
        rw [← symmDiff_assoc,symmDiff_symmDiff_cancel_left]⟩
    exact Finset.Subset.antisymm (step _ _ hs) (step _ _ (by rwa [symmDiff_comm]))

theorem css_bound (hk : 2 ≤ K) {p q : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    GeoRisk (geometry (logicalOfCode A rows hw hd) hk hq) p q ≤
    affinity (endpoint w p q p) (endpoint w p q (3/4)) ^ M / (floorBase K p)^A.distX :=
  (bound (logicalOfCode A rows hw hd) hk (by unfold CSSCode.distX; omega) hp hr hq).2

-- A nonempty example with two measured checks, one selected and one other.
theorem example3 : ∃ F : Checks 3 1 2 1, Nonempty (Logical F 3) := by
  let R : Row 1 1 ≃ Fin 2 := finSumFinEquiv
  have size : ∀ j, (rep3CSSCode.checkZ (R (.inl j))).card = 2 := by
    intro j
    fin_cases j
    decide
  have dis : ∀ i j, i ≠ j → Disjoint (rep3CSSCode.checkZ (R (.inl i)))
      (rep3CSSCode.checkZ (R (.inl j))) := by
    intro i j h
    exact False.elim (h (Subsingleton.elim _ _))
  exact ⟨_,⟨logicalOfCode rep3CSSCode R size dis⟩⟩

-- Two genuinely distinct selected supports and two remaining rows on the
-- six-site code. Permute the rows so that checks 0 and 2 come first.
theorem example6 : ∃ F : Checks 6 2 2 2, Nonempty (Logical F 3) := by
  let R : Row 2 2 ≃ Fin 4 :=
    (finSumFinEquiv (m := 2) (n := 2)).trans (Equiv.swap 1 2)
  have size : ∀ j, (twoBlockRep3CSSCode.checkZ (R (.inl j))).card = 2 := by
    intro j
    fin_cases j <;> decide
  have dis : ∀ i j, i ≠ j → Disjoint (twoBlockRep3CSSCode.checkZ (R (.inl i)))
      (twoBlockRep3CSSCode.checkZ (R (.inl j))) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨_,⟨logicalOfCode twoBlockRep3CSSCode R size dis⟩⟩

end
end RenewalQEC.DisjointCSS
