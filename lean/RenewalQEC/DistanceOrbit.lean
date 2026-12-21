import RenewalQEC.DistanceTheorems
import RenewalQEC.DistancePolicies

/-! # Ideal records. Supported orbits for a common odd shift -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}

/-- Positivity and strict separation needed at a finite distance. -/
structure Law (K m : ℕ) (p : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  hk : 2 ≤ K
  hd : ((K:ℝ)+1)*p^(2*m+1) < a^(2*m+1)
  hp : 0 < p
  ha : 2*p < a
  hb : 0 < b
  hb' : b ≤ p
  hc : 0 < c
  hc' : c < p

namespace Law

variable (P : Law K m p)

def prob := site K P.a P.b P.c p
def tab := experiment P.prob 0 (2*m)
def opt := mapZero P.tab

theorem posA : 0 < P.a := by linarith [P.hp,P.ha]
theorem posK (_P : Law K m p) : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) _P.hk
theorem prob_nn (z) : 0 ≤ P.prob z := site_nn P.posA.le P.hb.le P.hc.le P.hp.le _
theorem tab_nn (y b) : 0 ≤ P.tab y b := experiment_nn P.prob_nn ⟨le_rfl,zero_le_one⟩ _ y b

theorem prob_live (z) : 0 < P.prob z ↔ live z := by
  classical
  rcases z with ⟨u,_|_⟩
  · simp only [prob,site,live,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> simp_all only [P.posA,P.hc,lt_self_iff_false,true_or,or_true]
    tauto
  · simp only [prob,site,live,singles,Finset.mem_filter,Finset.mem_univ,true_and,
      single,↓reduceIte]
    split_ifs <;> simp only [P.hb,P.hp,lt_self_iff_false] <;> tauto

theorem mass_pos (x : Pattern K m) : 0 < iidMass P.prob x ↔ ∀ i, live (x i) := by
  constructor
  · intro h i
    apply (P.prob_live _).mp
    exact (P.prob_nn _).lt_of_ne fun he => h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) he.symm)
  · intro h; exact Finset.prod_pos fun i _ => (P.prob_live _).mpr (h i)

theorem shifted_score (x : Pattern K m) (d : Bool) :
    P.tab (clean x) (d ^^ label x) = ∑ u, ∏ i, P.prob (move u d (x i)) :=
  moved_score P.prob x d

end Law

def boundaryHist (K : ℕ) (z : Places m → Boundary) : Pattern K m := boundaryWord K ∘ z

def spoke (u : Mask K) (e : Bool) (R : Finset (Places m)) : Pattern K m :=
  fun i => if i ∈ R then (u,true) else (flat K e,false)

def InSpoke (x : Pattern K m) :=
  ∃ (u : Mask K) (e : Bool) (R : Finset (Places m)), interior u ∧ R.Nonempty ∧ (R = Finset.univ → e = false) ∧ x = spoke u e R

def OnEdge (x : Pattern K m) := ∀ i, ∃ t, (x i).1 = flat K t

def CanFlip (x : Pattern K m) := ∃ u : Mask K, ∀ i, live (move u true (x i))

theorem onEdge_iff (x : Pattern K m) : OnEdge x ↔ ∃ z, x = boundaryHist K z := by
  constructor
  · intro h
    choose t ht using h
    refine ⟨fun i => (t i,t i ^^ (x i).2),funext fun i => Prod.ext (ht i) ?_⟩
    change (x i).2 = (t i ^^ (t i ^^ (x i).2))
    simp
  · rintro ⟨z,rfl⟩ i; exact ⟨(z i).1,rfl⟩

theorem flat_inj (hk : 0 < K) : Function.Injective (flat K) :=
  fun _ _ h => congrFun h ⟨0,hk⟩

theorem sing_interior {u : Mask K} (hu : u ∈ singles K) (hn : ¬∃ t, u = flat K t) :
    interior u := by
  classical
  simp only [singles,Finset.mem_filter,Finset.mem_univ,true_and] at hu
  exact hu.resolve_left (fun h => hn ⟨false,h⟩) |>.resolve_left (fun h => hn ⟨true,h⟩)

theorem no_other (hk : 0 < K) {u : Mask K} (h : interior u) :
    complement u ∉ singles K := by
  intro hc
  have hu : u ∈ singles K := by
    classical
    simp [singles,h]
  obtain ⟨t,ht⟩ := opposite_single hk u hu hc
  cases t
  · exact (interior_not_flat h hk).1 ht
  · exact (interior_not_flat h hk).2 ht

theorem mx_comm (u v : Mask K) : mx u v = mx v u := by funext i; simp [mx,Bool.xor_comm]

theorem mx_of_eq {w u v : Mask K} (h : mx w u = v) : w = mx u v := by
  rw [← h,mx_comm w u,mx_cancel]

theorem alt_flat (u : Mask K) (e : Bool) :
    mx (mx u (flat K e)) (flat K (!e)) = complement u := by
  funext i; cases e <;> simp [mx,flat,complement]

theorem alt_single (hk : 0 < K) {u : Mask K} (hi : interior u)
    (e : Bool) (z : Site K) (hz : live z) (hg : live (move (mx u (flat K e)) true z)) :
    z = (u,true) ∨ z = (flat K e,false) := by
  rcases z with ⟨v,_|_⟩
  · simp only [live,move,Bool.false_eq_true,Bool.true_xor,Bool.not_false,↓reduceIte] at hz hg
    obtain ⟨t,rfl⟩ : ∃ t, v = flat K t := hz.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    by_cases h : t = e
    · exact Or.inr (by rw [h])
    have he : t = !e := by revert h; cases t <;> cases e <;> decide
    rw [he,alt_flat] at hg
    exact False.elim (no_other hk hi hg)
  · simp only [live,move,Bool.false_eq_true,Bool.true_xor,Bool.not_true,↓reduceIte] at hz hg
    obtain ⟨t,ht⟩ : ∃ t, mx (mx u (flat K e)) v = flat K t :=
      hg.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have hv := mx_of_eq ((mx_comm _ _).trans ht)
    by_cases h : t = e
    · left; rw [hv,h,mx_comm u (flat K e),mx_comm _ (flat K e),mx_cancel]
    have he : t = !e := by revert h; cases t <;> cases e <;> decide
    rw [hv,he,alt_flat] at hz
    exact False.elim (no_other hk hi hz)

theorem orbit_cases (hk : 0 < K) {x : Pattern K m} (hx : ∀ i, live (x i)) (hf : CanFlip x) :
    OnEdge x ∨ InSpoke x := by
  by_cases h : OnEdge x
  · exact Or.inl h
  unfold OnEdge at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hj' := hx j
  have hjt : (x j).2 = true := by
    by_contra hn
    simp [live,hn,hj] at hj'
  have hi := sing_interior (show (x j).1 ∈ singles K from by simpa [live,hjt] using hj')
    (not_exists.mpr hj)
  obtain ⟨w,hw⟩ := hf
  have hg := hw j
  simp [move,live,hjt] at hg
  obtain ⟨e,he⟩ : ∃ e, mx w (x j).1 = flat K e :=
    hg.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  rw [mx_of_eq he] at hw
  let R := oddSet x
  refine Or.inr ⟨(x j).1,if R = Finset.univ then false else e,R,hi,⟨j,by simp [R,oddSet,hjt]⟩,
    fun h => if_pos h,funext fun i => ?_⟩
  have ht : i ∈ R ↔ (x i).2 = true := by simp [R,oddSet]
  rcases alt_single hk hi e _ (hx i) (hw i) with hu | hu
  · rw [spoke,if_pos (ht.mpr (by rw [hu])),hu]
  · have hn : i ∉ R := fun h => by have := ht.mp h; simp [hu] at this
    rw [spoke,if_neg hn,if_neg (show R ≠ Finset.univ from fun h => hn (h ▸ Finset.mem_univ i)),hu]


end
end RenewalQEC.Distance
