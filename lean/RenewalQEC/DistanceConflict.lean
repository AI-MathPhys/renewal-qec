import RenewalQEC.DistanceIndex

/-! # F.1. Exhaustion of the records with two low-weight classes -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ}

def active (x : Pattern K m) :=
  Finset.univ.filter (fun i => x i ≠ (flat K false,false))

def oddSet (x : Pattern K m) := Finset.univ.filter (fun i => (x i).2)

def live (z : Site K) : Prop :=
  if z.2 then z.1 ∈ singles K else z.1 = flat K false ∨ z.1 = flat K true

def light (x : Pattern K m) := (∀ i, live (x i)) ∧ (active x).card ≤ m+1

def lightAt (y : Record K (2*m)) (b : Bool) :=
  ∃ x : Pattern K m, clean x = y ∧ label x = b ∧ light x

def uniMap (k : Finset (Places m) × Mask K) := clean (two k.1 k.2)
def unis (K m : ℕ) := (majorSets m ×ˢ singles K).image uniMap
def splits (K m : ℕ) := (splitKeys m).image (splitMap K)

theorem odd_subset (x : Pattern K m) : oddSet x ⊆ active x := by
  intro i hi
  have ht := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,fun h => by simp [h] at ht⟩

theorem odd_complement {x y : Pattern K m} (h : clean x = clean y) (hl : label y = !label x) :
    oddSet y = Finset.univ \ oddSet x := by
  ext i
  have hi : (y i).2 = !(x i).2 := by
    change (fun k => (y k).2) i = !((fun k => (x k).2) i)
    rw [← terminal_recover y,← h,hl,terminal_flip,terminal_recover]
  simp [oddSet,hi]

theorem odd_single {x : Pattern K m} (h : light x) (hc : (oddSet x).card = m+1) :
    SingleOn x (oddSet x) := by
  have he := Finset.eq_of_subset_of_card_le (odd_subset x) (h.2.trans hc.ge)
  refine ⟨fun i => by simp [oddSet],fun i hi => ?_⟩
  rw [he] at hi
  simp [active] at hi
  exact congrArg Prod.fst hi

theorem shift_prefix {x y : Pattern K m} (he : clean x = clean y) :
    ∃ u : Mask K, ∀ i, (y i).1 = mx u (x i).1 := by
  let a : Chain K (2*m) := fun i => (x i).1
  let b : Chain K (2*m) := fun i => (y i).1
  let u := mx (b 0) (a 0)
  have h : b = translate (fun _ => u) a := by
    apply anchored_injective
    refine Prod.ext ?_ ?_
    · change b 0 = mx (mx (b 0) (a 0)) (a 0)
      funext i; simp [mx]
    · change diff b = diff (translate (fun _ => u) a)
      rw [constant_diff]; exact congrArg Prod.snd he.symm
  exact ⟨u,fun i => congrFun h i⟩

theorem minority_extra {x y : Pattern K m} (h : clean x = clean y)
    (hl : label y = !label x) (hy : light y) (hc : (oddSet x).card = m+1) :
    (oddSet x ∩ active y).card ≤ 1 := by
  have he := odd_complement h hl
  have hsub := odd_subset y
  have hcard : (oddSet y).card = m := by
    rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),hc,Finset.card_univ,Fintype.card_fin]
    omega
  have hg : oddSet x ∩ active y = active y \ oddSet y := by
    ext i; simp [he,and_comm]
  rw [hg,Finset.card_sdiff_of_subset hsub,hcard]
  have := hy.2; omega

theorem opposite_single (hk : 0 < K) (u : Mask K) (h : u ∈ singles K)
    (hc : complement u ∈ singles K) : ∃ t : Bool, u = flat K t := by
  classical
  simp only [singles, Finset.mem_filter,Finset.mem_univ,true_and] at h hc
  rcases h with h|h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩
  obtain ⟨h0,h1⟩ := interior_ends h hk
  exfalso
  rcases hc with ha|ha|ha
  · have := congrFun ha ⟨0,hk⟩; simp [complement,flat,h0] at this
  · have := congrFun ha ⟨K-1,by omega⟩; simp [complement,flat,h1] at this
  · have := (interior_ends ha hk).1; simp [complement,h0] at this

theorem uniform_mem {R : Finset (Places m)} (hr : R.card = m+1)
    {x : Pattern K m} (hx : SingleOn x R) {u : Mask K} (hu : u ∈ singles K)
    (h : ∀ i ∈ R, (x i).1 = u) : clean x ∈ unis K m := by
  have he : x = two R u := by
    funext i
    by_cases hi : i ∈ R
    · rw [two,if_pos hi]; exact Prod.ext (h i hi) ((hx.1 i).mpr hi)
    rw [two,if_neg hi]
    exact Prod.ext (hx.2 i hi) (Bool.eq_false_iff.mpr (fun h' => hi ((hx.1 i).mp h')))
  exact Finset.mem_image.mpr ⟨(R,u),Finset.mem_product.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hr⟩,hu⟩,congrArg clean he.symm⟩

theorem mixed_mem {R : Finset (Places m)} (hr : R.card = m+1) {j : Places m}
    (hj : j ∈ R) (t : Bool) :
    clean (mixed R j (flat K t) (flat K (!t))) ∈ splits K m := by
  by_cases ht : t ∈ directions m
  · exact Finset.mem_image.mpr ⟨⟨R,j,t⟩,split_index.mpr ⟨hr,hj,ht⟩,rfl⟩
  have hm : m = 1 := by by_contra hn; simp [directions,hn] at ht
  have ht' : t = true := by simpa [directions,hm] using ht
  have hc : (R.erase j).card = 1 := by rw [Finset.card_erase_of_mem hj,hr,hm]
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
  have he (i) : i ≠ j ∧ i ∈ R ↔ i = k := by
    rw [← Finset.mem_erase, hk,Finset.mem_singleton]
  obtain ⟨hkj,hk'⟩ := (he k).mpr rfl
  refine Finset.mem_image.mpr ⟨⟨R,k,false⟩,split_index.mpr ⟨hr,hk',by simp [directions,hm]⟩,?_⟩
  apply congrArg clean
  funext i
  by_cases hi : i = j
  · subst i; simp [mixed,two,hkj.symm,hj,ht']
  by_cases h : i ∈ R
  · have hik := (he i).mp ⟨hi,h⟩
    simp [mixed,two,hik,hkj,hk',ht']
  have hn : i ≠ k := fun e => h ((he i).mpr e).2
  simp [mixed,two,hi,h,hn]

theorem majority_case (hk : 0 < K) (hm : 0 < m) {x y : Pattern K m}
    (h : clean x = clean y) (hl : label y = !label x) (hx : light x) (hy : light y)
    (hc : (oddSet x).card = m+1) : clean x ∈ unis K m ∨ clean x ∈ splits K m := by
  let R := oddSet x
  have hs := odd_single hx hc
  obtain ⟨u,hu⟩ := shift_prefix h.symm
  have hodd (i) (hi : i ∈ R) : (x i).1 ∈ singles K := by
    simpa [live,(hs.1 i).mpr hi] using hx.1 i
  have hg (i) (hi : i ∈ R) (hn : i ∉ active y) : (x i).1 = u := by
    simp [active] at hn
    rw [hu,hn]; exact (mx_const u).1
  have he : (R ∩ active y).card ≤ 1 := minority_extra h hl hy hc
  have hn : ¬ R ⊆ active y := by
    intro ha
    rw [Finset.inter_eq_left.mpr ha] at he
    change R.card = m+1 at hc
    omega
  obtain ⟨k,hk',hk0⟩ := Finset.not_subset.mp hn
  have hs' := hodd k hk'
  rw [hg k hk' hk0] at hs'
  by_cases ha : ∀ i ∈ R, (x i).1 = u
  · exact Or.inl (uniform_mem hc hs hs' ha)
  push Not at ha
  obtain ⟨j,hj,hj'⟩ := ha
  have hj0 : j ∈ active y := by by_contra h'; exact hj' (hg j hj h')
  have ht : (y j).2 = false := by
    have hjy : j ∉ oddSet y := by
      rw [odd_complement h hl]
      exact fun hh => (Finset.mem_sdiff.mp hh).2 hj
    simpa [oddSet] using hjy
  have hyj : (y j).1 = flat K true := by
    rcases (show (y j).1 = flat K false ∨ (y j).1 = flat K true from
      by simpa [live,ht] using hy.1 j) with h1|h1
    · exact False.elim (hj' (by rw [hu,h1,(mx_const u).1]))
    exact h1
  have hjc : (x j).1 = complement u := by rw [hu,hyj,(mx_const u).2]
  have hcs := hodd j hj
  rw [hjc] at hcs
  obtain ⟨t,rfl⟩ := opposite_single hk u hs' hcs
  have hmixed : x = mixed R j (flat K t) (flat K (!t)) := by
    funext i
    by_cases hi : i = j
    · subst i; rw [mixed,if_pos rfl]; exact Prod.ext hjc ((hs.1 j).mpr hj)
    rw [mixed,if_neg hi]
    by_cases hi' : i ∈ R
    · have hn' : i ∉ active y := fun ha' => hi (Finset.card_le_one.mp he i
          (Finset.mem_inter.mpr ⟨hi',ha'⟩) j (Finset.mem_inter.mpr ⟨hj,hj0⟩))
      rw [two,if_pos hi']
      exact Prod.ext (hg i hi' hn') ((hs.1 i).mpr hi')
    rw [two,if_neg hi']
    exact Prod.ext (hs.2 i hi') (Bool.eq_false_iff.mpr fun g => hi' ((hs.1 i).mp g))
  right
  exact (congrArg clean hmixed).symm ▸ mixed_mem hc hj t

theorem conflict_exhaustion (hk : 0 < K) (hm : 0 < m) {z : Record K (2*m)}
    (h0 : lightAt z false) (h1 : lightAt z true) :
    z ∈ unis K m ∨ z ∈ splits K m := by
  obtain ⟨x,rfl,hx,hx'⟩ := h0
  obtain ⟨y,hy,hy',hy''⟩ := h1
  have hl : label y = !label x := by rw [hx,hy']; rfl
  have ht := congrArg Finset.card (odd_complement hy.symm hl)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at ht
  have hA := (Finset.card_le_card (odd_subset x)).trans hx'.2
  have hB := (Finset.card_le_card (odd_subset y)).trans hy''.2
  by_cases hc : (oddSet x).card = m+1
  · exact majority_case hk hm hy.symm hl hx' hy'' hc
  rw [← hy]
  exact majority_case hk hm hy (by rw [hl,Bool.not_not]) hy'' hx' (by omega)


end
end RenewalQEC.Distance
