import RenewalQEC.GConnector

/-! # G.5. Centered horizontal inclusion, including clipped edge checks -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m M : ℕ}

def place (h : m ≤ M) (j : Axis m) : Axis M := ⟨M-m+j.val,by omega⟩

theorem place_inj (h : m ≤ M) : Function.Injective (place h) := by
  intro i j he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : M-m+i.val = M-m+j.val))

theorem place_center (h : m ≤ M) : place h (center m) = center M := by
  simp only [place,center,Fin.ext_iff]
  omega

theorem place_law (h : m ≤ M) (p v r : ℝ) (i : Axis m) (a : Axis M) (j : Axis m) :
    localLaw p v r (a,place h j) = localLaw p v r (i,j) := by
  simp only [localLaw,← place_center h,(place_inj h).eq_iff]

def aligned (m M i I : ℕ) := (M-m + I%2)%2 = i%2

def placeGroup (h : m ≤ M) (I : ℕ) (k : Fin (m+1)) : Fin (M+1) :=
  ⟨(M-m+I%2)/2+k.val,by omega⟩

theorem placeGroup_inj (h : m ≤ M) (I : ℕ) : Function.Injective (placeGroup h I) := by
  intro k l he
  simp only [placeGroup,Fin.ext_iff] at he
  omega

theorem place_group (h : m ≤ M) {i I : ℕ} (ha : aligned m M i I) (j : Axis m) :
    groupAt I (place h j) = placeGroup h I (groupAt i j) := by
  simp only [groupAt,place,placeGroup,Fin.ext_iff]
  unfold aligned at ha
  omega

theorem place_iff (h : m ≤ M) {i I : ℕ} (ha : aligned m M i I)
    (j : Axis m) (k : Fin (m+1)) :
    groupAt I (place h j) = placeGroup h I k ↔ groupAt i j = k := by
  rw [place_group h ha,(placeGroup_inj h I).eq_iff]

def pad (h : m ≤ M) (x : Axis m → Bool) (z : Axis M → Bool) (j : Axis M) : Bool :=
  if hj : M-m ≤ j.val ∧ j.val ≤ M+m then x ⟨j.val-(M-m),by omega⟩ else z j

theorem pad_inside (h : m ≤ M) (x : Axis m → Bool) (z : Axis M → Bool) (j : Axis m) :
    pad h x z (place h j) = x j := by
  rw [pad,dif_pos (by simp only [place]; omega)]
  exact congrArg x (Fin.ext (by simp only [place]; omega))

theorem pad_outside (h : m ≤ M) (x : Axis m → Bool) (z : Axis M → Bool)
    (j : Outside (place h)) : pad h x z j.val = z j.val := by
  rw [pad,dif_neg]
  intro hj
  exact j.property ⟨⟨j.val.val-(M-m),by omega⟩,Fin.ext (by simp only [place]; omega)⟩

open scoped Classical in
def exterior (h : m ≤ M) (I : ℕ) (k : Fin (M+1)) (z : Axis M → Bool) :=
  ∏ j : Outside (place h), if groupAt I j.val = k then paritySign (z j.val) else 1

theorem padded_stripe (h : m ≤ M) {i I : ℕ} (ha : aligned m M i I)
    (x : Axis m → Bool) (z : Axis M → Bool) (k : Fin (m+1)) :
    stripeSign (pad h x z) I (placeGroup h I k) =
      stripeSign x i k * exterior h I (placeGroup h I k) z := by
  classical
  let e := extend (place h) (place_inj h)
  unfold stripeSign
  rw [← e.prod_comp,Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_) (prod_congr rfl fun j _ => ?_)
  · change (if groupAt I (place h j) = placeGroup h I k then
      paritySign (pad h x z (place h j)) else 1) = _
    simp only [place_iff h ha,pad_inside]
  · change (if groupAt I j.val = placeGroup h I k then paritySign (pad h x z j.val) else 1) = _
    rw [pad_outside]

theorem outside_stripe (h : m ≤ M) {i I : ℕ} (ha : aligned m M i I)
    (x : Axis m → Bool) (z : Axis M → Bool) (k : Fin (M+1))
    (hk : k ∉ Set.range (placeGroup h I)) :
    stripeSign (pad h x z) I k = exterior h I k z := by
  classical
  let e := extend (place h) (place_inj h)
  unfold stripeSign
  rw [← e.prod_comp,Fintype.prod_sum_type]
  have he (j : Axis m) : groupAt I (e (.inl j)) ≠ k := by
    intro he
    exact hk ⟨groupAt i j,(place_group h ha j).symm.trans he⟩
  rw [prod_eq_one (fun j _ => if_neg (he j)),one_mul]
  refine prod_congr rfl fun j _ => ?_
  change (if groupAt I j.val = k then paritySign (pad h x z j.val) else 1) = _
  rw [pad_outside]

end
end RenewalQEC.Distance.Surface.Square
