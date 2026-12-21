import RenewalQEC.DistancePatterns

/-! # F.1. Counting records on the majority terminal support -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ}

def SingleOn (x : Pattern K m) (R : Finset (Places m)) :=
  (∀ i, (x i).2 = true ↔ i ∈ R) ∧ ∀ i, i ∉ R → (x i).1 = flat K false

theorem singleOn_unique (hm : 0 < m) {x y : Pattern K m} {R S : Finset (Places m)}
    (hr : R.card = m+1) (hs : S.card = m+1)
    (hx : SingleOn x R) (hy : SingleOn y S) (he : clean x = clean y) :
    R = S ∧ x = y := by
  have ht : label x = label y := by
    by_contra hn
    have hz : label y = !label x := by
      revert hn; cases label x <;> cases label y <;> simp
    have hc : S = Finset.univ \ R := by
      ext i
      have hi : (y i).2 = !(x i).2 := by
        change (fun k => (y k).2) i = !((fun k => (x k).2) i)
        rw [← terminal_recover y,← he,hz,terminal_flip,terminal_recover]
      simp [← hx.1,← hy.1,hi]
    rw [hc,Finset.card_sdiff_of_subset (Finset.subset_univ _),hr,Finset.card_univ,
      Fintype.card_fin] at hs
    omega
  have hp : (fun k => (x k).2) = fun k => (y k).2 := by
    rw [← terminal_recover x,← terminal_recover y,he,ht]
  have hRS : R = S := by
    ext i
    rw [← hx.1,← hy.1,show (x i).2 = (y i).2 from congrFun hp i]
  subst S
  have hb : (Finset.univ \ R).Nonempty := by
    rw [← Finset.card_pos,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),hr,Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj⟩ := hb
  have hj' := (Finset.mem_sdiff.mp hj).2
  let a : Chain K (2*m) := fun i => (x i).1
  let b : Chain K (2*m) := fun i => (y i).1
  let u := mx (a 0) (b 0)
  have he' : a = translate (fun _ => u) b := by
    apply anchored_injective
    refine Prod.ext ?_ ?_
    · change a 0 = mx (mx (a 0) (b 0)) (b 0)
      funext i; simp [mx]
    · change diff a = diff (translate (fun _ => u) b)
      rw [constant_diff]; exact congrArg Prod.snd he
  have hu : u = flat K false := by
    have hj0 : (x j).1 = mx u (y j).1 := congrFun he' j
    rw [hx.2 _ hj',hy.2 _ hj',(mx_const u).1] at hj0
    exact hj0.symm
  refine ⟨rfl,funext fun i => Prod.ext ?_ (congrFun hp i)⟩
  have hi : (x i).1 = mx u (y i).1 := congrFun he' i
  rw [hi,hu]
  funext k; simp [mx,flat]

def majorSets (m : ℕ) := (Finset.univ : Finset (Places m)).powersetCard (m+1)

def directions (m : ℕ) : Finset Bool := if m = 1 then {false} else Finset.univ

def splitKeys (m : ℕ) := (majorSets m).sigma fun R => R ×ˢ directions m

def splitMap (K : ℕ) (k : Σ _R : Finset (Places m), Places m × Bool) :=
  clean (mixed k.1 k.2.1 (flat K k.2.2) (flat K (!k.2.2)))

theorem split_index {R : Finset (Places m)} {j : Places m} {b : Bool} :
    (⟨R,j,b⟩ : Σ _R : Finset (Places m), Places m × Bool) ∈ splitKeys m ↔
      R.card = m+1 ∧ j ∈ R ∧ b ∈ directions m := by
  simp [splitKeys,majorSets]

theorem mixed_single {R : Finset (Places m)} {j : Places m} (hj : j ∈ R) (u v : Mask K) :
    SingleOn (mixed R j u v) R := by
  constructor
  · intro i
    by_cases he : i = j
    · simp [he,mixed,hj]
    · by_cases hi : i ∈ R <;> simp [mixed,two,he,hi]
  · intro i hi
    have h : i ≠ j := by rintro rfl; exact hi hj
    simp [mixed,two,h,hi]

theorem split_injective (hk : 0 < K) (hm : 0 < m) :
    Set.InjOn (splitMap (m := m) K) ↑(splitKeys m) := by
  rintro ⟨R,j,b⟩ h1 ⟨S,k,c⟩ h2 h
  obtain ⟨hr,hj,hb⟩ := split_index.mp h1
  obtain ⟨hs,hk',hc⟩ := split_index.mp h2
  obtain ⟨rfl,hx⟩ := singleOn_unique hm hr hs (mixed_single hj (flat K b) (flat K (!b)))
    (mixed_single hk' (flat K c) (flat K (!c))) h
  have he (i) (hi : i ∈ R) : (if i = j then !b else b) = (if i = k then !c else c) := by
    have he' := congrFun (congrArg Prod.fst (congrFun hx i)) ⟨0,hk⟩
    simp only [mixed,two,if_pos hi] at he'
    by_cases hj' : i = j <;> by_cases hki : i = k <;>
      split_ifs at he' ⊢ <;> exact he'
  have hbc : b = c := by
    by_cases h1' : m = 1
    · simp [directions,h1'] at hb hc
      exact hb.trans hc.symm
    have hn : ¬ R ⊆ ({j,k} : Finset (Places m)) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hu := Finset.card_insert_le j ({k} : Finset (Places m))
      rw [Finset.card_singleton] at hu
      omega
    obtain ⟨i,hi,hn'⟩ := Finset.not_subset.mp hn
    simp at hn'
    simpa [hn'.1,hn'.2] using he i hi
  subst c
  have he' := he j hj
  by_cases hjk : j = k
  · subst k; rfl
  · simp [hjk] at he'

theorem split_count (hk : 0 < K) (hm : 0 < m) :
    ((splitKeys m).image (splitMap K)).card =
      (2*m+1).choose (m+1) * ((m+1) * if m = 1 then 1 else 2) := by
  rw [Finset.card_image_of_injOn (split_injective hk hm)]
  unfold splitKeys
  rw [Finset.card_sigma]
  have h : (directions m).card = if m = 1 then 1 else 2 := by
    by_cases he : m = 1 <;> simp [directions,he]
  calc
    _ = ∑ _R ∈ majorSets m, (m+1)*(directions m).card := Finset.sum_congr rfl fun R hR => by
      rw [Finset.card_product,(Finset.mem_powersetCard.mp hR).2]
    _ = _ := by simp [majorSets,Finset.card_powersetCard,h]


end
end RenewalQEC.Distance
