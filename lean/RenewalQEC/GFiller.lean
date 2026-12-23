import RenewalQEC.GInnerGate

/-! # G.5. Filling a free row with a prescribed terminal change -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m M : ℕ} {v w p q r : ℝ}

def blank (v : Vector3 m) : Vector3 m := fun k => (flat 2 false,(v k).2)

theorem blank_odd (a : Vector3 m) (ha : odd a) : odd (blank a) := ha

theorem cap_solution (a : Vector3 m) :
    ∃ f : Axis m → Bool, ∀ i : ℕ, stripe f i = (fun k => (a k).2) := by
  obtain ⟨f,h0,h1⟩ := (connector (m := m) (fun k => (a k).2) (fun k => (a k).2)).mpr rfl
  refine ⟨f,fun i => ?_⟩
  have he : stripe f i = stripe f (i%2) := by
    funext k
    have hj (j : Axis m) : groupAt i j = groupAt (i%2) j := by
      rw [Fin.ext_iff]; simp only [groupAt,Nat.mod_mod]
    unfold stripe stripeSign
    exact congrArg encode (prod_congr rfl fun j _ => by rw [hj j])
  rw [he]
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi
  · rwa [hi]
  rwa [hi]

def filler (f : Axis m → Bool) : Trial m :=
  (fun u => (flat 2 false,f u.2),fun _ => false)

theorem cap_sign (a : Vector3 m) {f : Axis m → Bool}
    (hf : ∀ i, stripe f i = (fun k => (a k).2))
    (i : ℕ) (k : Fin (m+1)) (t : TimeSlot) :
    flux (filler (fun _ => false)) (filler f) 0 i k t =
      paritySign (entry (blank a k) t) := by
  have hz : stripeSign (m := m) (fun _ => false) i k = 1 := by simp [stripeSign,paritySign]
  cases t with
  | none =>
    change stripeSign (fun _ => false) i k * stripeSign f i k = paritySign (a k).2
    rw [hz,one_mul,← stripe_exact,hf]
  | some j =>
    change stripeSign (m := m) (fun _ => false) i k *
      stripeSign (fun _ => false) i k = paritySign false
    rw [hz,one_mul]
    rfl

theorem cap_carries {a : Vector3 m} {f : Axis m → Bool}
    (hf : ∀ i, stripe f i = (fun k => (a k).2)) {h : m ≤ M}
    {X Y : Trial M} {A : Axis M}
    (hc : copies h X Y A (filler (fun _ => false)) (filler f) 0) (I : ℕ) :
    carries h X Y A I (blank a) :=
  hc.carry (i := M-m+I%2) (by unfold aligned; rfl) (cap_sign a hf _)

def Affordable (p v q r c : ℝ) :=
  (∀ (M : ℕ) (u : Pos M) b, c ≤ localLaw p v r u (flat 2 false,b)) ∧
  ∀ b, c ≤ bern q b

theorem affordable (h : Params p v q r) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c ∈ Set.Ioc (0:ℝ) 1, Affordable p v q r c := by
  let f (b : Bool) := min (bern q b)
    (min (measured 0.03 v r (flat 2 false,b)) (measured p 0.03 r (flat 2 false,b)))
  have hp (b : Bool) : 0 < f b := by
    have ha : allowed (flat 2 false) := .inl (.inl rfl)
    refine lt_min ?_ (lt_min ((measured_support (valid_center h.recur) h.late _).mpr ha)
      ((measured_support h.bulk h.late _).mpr ha))
    unfold bern; split
    · exact hq.1
    exact sub_pos.mpr hq.2
  let c := min 1 (min (f true) (f false))
  have he (b) : c ≤ f b := (min_le_right _ _).trans (by
    cases b
    · exact min_le_right _ _
    exact min_le_left _ _)
  refine ⟨c,⟨lt_min zero_lt_one (lt_min (hp true) (hp false)),min_le_left _ _⟩,?_,
    fun b => (he b).trans (min_le_left _ _)⟩
  intro M u b
  have hb := (he b).trans (min_le_right _ _)
  unfold localLaw
  split
  · exact hb.trans (min_le_left _ _)
  exact hb.trans (min_le_right _ _)

theorem affordable_both (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c ∈ Set.Ioc (0:ℝ) 1, Affordable p v q r c ∧ Affordable p w q r c := by
  obtain ⟨a,ha,hu⟩ := affordable h hq
  obtain ⟨b,hb,hz⟩ := affordable {h with recur := hw} hq
  exact ⟨min a b,⟨lt_min ha.1 hb.1,(min_le_left _ _).trans ha.2⟩,
    ⟨fun i j t => (min_le_left _ _).trans (hu.1 i j t),fun t => (min_le_left _ _).trans (hu.2 t)⟩,
    ⟨fun i j t => (min_le_right _ _).trans (hz.1 i j t),fun t => (min_le_right _ _).trans (hz.2 t)⟩⟩

end
end RenewalQEC.Distance.Surface.Square
