import RenewalQEC.GRowParity

/-! # G.5. Half-interface shifts, including the two free boundaries -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m : ℕ}

abbrev Vector3 (m : ℕ) := Fin (m+1) → Site 2

/-- The parity of the natural number i specifies the phase. Use i = 1 for
the missing upper interface, and i = 2*m for the missing lower interface. -/
def groupAt (i : ℕ) (j : Axis m) : Fin (m+1) := ⟨(j.val+i%2)/2,by omega⟩

def groupSign (x : Pos m → Bool) (i : ℕ) (a : Axis m) (k : Fin (m+1)) :=
  ∏ j : Axis m, if groupAt i j = k then paritySign (x (a,j)) else 1

def half (s : Trial m) (i : ℕ) (a : Axis m) : Vector3 m := fun k =>
  (fun t => encode (groupSign (fun u => (s.1 u).1 t) i a k),
    encode (groupSign (lastBits s) i a k))

def plus (x y : Site 2) : Site 2 := (mx x.1 y.1,x.2 ^^ y.2)
def delta (s : Pair m) (i : ℕ) (a : Axis m) : Vector3 m := fun k =>
  plus (half s.1 i a k) (half s.2 i a k)

def odd (x : Vector3 m) := (∏ k, paritySign (x k).2) = -1
def support3 (x : Vector3 m) := univ.filter fun k => x k ≠ (flat 2 false,false)
def sites (s : Pair m) (a : Axis m) := univ.filter fun j => s.1.1 (a,j) ≠ s.2.1 (a,j)

theorem half_parity (s : Trial m) (i : ℕ) (a : Axis m) :
    (∏ k, paritySign (half s i a k).2) = rowSign s a := by
  have hu (k : Fin (m+1)) : groupSign (lastBits s) i a k ^ 2 = 1 := by
    unfold groupSign
    rw [← prod_pow]
    refine prod_eq_one fun _ _ => ?_
    split
    · exact Methods.Patch.unit _
    · simp
  simp only [half,decode (hu _)]
  unfold groupSign
  rw [prod_comm]
  simp [rowSign]

theorem odd_delta {s : Pair m} {o : Out m} (hl : outcome s.1 = o)
    (hr : outcome s.2 = opposite o) (i : ℕ) (a : Axis m) : odd (delta s i a) := by
  simp only [odd,delta,plus,paritySign_xor,prod_mul_distrib,half_parity]
  exact odd_rows hl hr a

theorem sparse_delta (s : Pair m) (i : ℕ) (a : Axis m) :
    (support3 (delta s i a)).card ≤ (sites s a).card := by
  refine le_trans (card_le_card (t := (sites s a).image (groupAt i)) ?_) card_image_le
  intro k hk
  by_contra hn
  have he (j : Axis m) (hj : groupAt i j = k) : s.1.1 (a,j) = s.2.1 (a,j) := by
    by_contra hd
    exact hn (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hd⟩,hj⟩)
  have hg (f : Site 2 → Bool) :
      groupSign (fun u => f (s.1.1 u)) i a k = groupSign (fun u => f (s.2.1 u)) i a k := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : groupAt i j = k
    · simp only [hj,ite_true,he j hj]
    · simp only [if_neg hj]
  have hh : half s.1 i a k = half s.2 i a k :=
    Prod.ext (funext fun t => congrArg encode (hg (fun z => z.1 t)))
      (congrArg encode (hg Prod.snd))
  apply (mem_filter.mp hk).2
  rw [delta,hh]
  exact Prod.ext (funext fun t => Bool.xor_self _) (Bool.xor_self _)

end
end RenewalQEC.Distance.Surface.Square
