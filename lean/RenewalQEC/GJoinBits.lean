import RenewalQEC.GPadTop

/-! # G.5. Sign tests for internal checks and exposed half interfaces -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m M : ℕ}

abbrev TimeSlot := Option (Fin 2)
def entry (a : Site 2) : TimeSlot → Bool
  | none => a.2
  | some t => a.1 t

def dataRow (s : Trial m) (a : Axis m) (t : TimeSlot) :=
  fun j => entry (s.1 (a,j)) t

def readAt (s : Trial m) (g : Gate m) : TimeSlot → Bool
  | none => false
  | some t => s.2 (g,t)

def flux (x y : Trial m) (a : Axis m) (i : ℕ) (k : Fin (m+1)) (t : TimeSlot) :=
  crossRow (dataRow x a t) (dataRow y a t) i k

def readDiff (x y : Trial m) (g : Gate m) (t : TimeSlot) :=
  paritySign (readAt x g t ^^ readAt y g t)

theorem half_exact (s : Trial m) (i : ℕ) (a : Axis m) (k : Fin (m+1)) (t : TimeSlot) :
    paritySign (entry (half s i a k) t) = stripeSign (dataRow s a t) i k := by
  cases t <;> exact stripe_exact _ _ _

theorem flux_of_shift {x y : Trial m} {a : Axis m} {i : ℕ} {v : Vector3 m}
    (h : half x i a = fun k => plus (v k) (half y i a k))
    (k : Fin (m+1)) (t : TimeSlot) : flux x y a i k t = paritySign (entry (v k) t) := by
  unfold flux crossRow
  rw [← half_exact,← half_exact,h]
  have he (u w : Site 2) : entry (plus u w) t = (entry u t ^^ entry w t) := by cases t <;> rfl
  rw [he,paritySign_xor,mul_assoc,paritySign_sq,mul_one]

theorem read_parity (s : Trial m) (g : Gate m) (t : TimeSlot) :
    paritySign (observedBits s g t) =
      stripeSign (dataRow s g.1.castSucc t) g.1.val g.2 *
      stripeSign (dataRow s g.1.succ t) g.1.val g.2 * paritySign (readAt s g t) := by
  cases t with
  | none =>
    rw [readAt,show paritySign false = 1 by rfl,mul_one]
    exact observed_exact s g
  | some j =>
    rw [observedBits,decode (by rw [mul_pow,check_unit,Methods.Patch.unit,one_mul])]
    rfl

theorem same_reading (x y : Trial m) (g : Gate m) (t : TimeSlot) :
    observedBits x g t = observedBits y g t ↔
    flux x y g.1.castSucc g.1.val g.2 t * flux x y g.1.succ g.1.val g.2 t =
      readDiff x y g t := by
  have he (a b : Bool) : a = b ↔ paritySign a * paritySign b = 1 := by
    cases a <;> cases b <;> norm_num [paritySign]
  rw [he,read_parity,read_parity,mul_mul_mul_comm,mul_mul_mul_comm
    (stripeSign (dataRow x g.1.castSucc t) _ _),← paritySign_xor]
  change _ * readDiff x y g t = (1:ℝ) ↔ _
  have hu : readDiff x y g t * readDiff x y g t = 1 := paritySign_sq _
  unfold flux crossRow
  constructor
  · intro hh
    rw [← mul_one (stripeSign _ _ _ * _ * _),← hu,← mul_assoc,hh,one_mul]
  intro hh
  rw [hh,hu]

theorem paired_flux {x y : Trial m} {i : Choice m}
    (he : report i.1.1 i.1.2 x = shifted i y) :
    (∀ k t, flux x y i.1.1 (low i.1.1) k t = paritySign (entry (i.2.1 k) t)) ∧
    (∀ k t, flux x y i.1.2 i.1.2.val k t = paritySign (entry (i.2.2 k) t)) ∧
    (∀ g : Gate m, i.1.1.val ≤ g.1.val → g.1.val < i.1.2.val → ∀ t,
      flux x y g.1.castSucc g.1.val g.2 t * flux x y g.1.succ g.1.val g.2 t =
        readDiff x y g t) := by
  refine ⟨flux_of_shift (v := i.2.1) (congrArg (fun z => z.2.1) he),
    flux_of_shift (v := i.2.2) (congrArg (fun z => z.2.2) he),?_⟩
  intro g ha hb t
  apply (same_reading x y g t).mp
  have hh := congrArg (fun z => z.1 g t) he
  simpa only [report,shifted,shift,inside,if_pos (And.intro ha hb)] using hh

end
end RenewalQEC.Distance.Surface.Square
