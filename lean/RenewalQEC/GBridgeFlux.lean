import RenewalQEC.GBridgeRow

/-! # G.5. Replacing the common row of two layouts without changing adjacent readings -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m M : ℕ} {X Y X' Y' : Trial M} {A : Axis M}

def agreesRow (X Y : Trial M) (A : Axis M) := ∀ j, X.1 (A,j) = Y.1 (A,j)

theorem same_flux (h : agreesRow X X' A) (k : agreesRow Y Y' A) (i : ℕ) :
    flux X Y A i = flux X' Y' A i := by
  funext j t
  have hl : dataRow X A t = dataRow X' A t := funext fun u => congrArg (fun a => entry a t) (h u)
  have hr : dataRow Y A t = dataRow Y' A t := funext fun u => congrArg (fun a => entry a t) (k u)
  rw [flux,flux,hl,hr]

theorem cap_flux {h : m ≤ M} {f : Axis m → Bool}
    (hx : copies h X Y A (filler fun _ => false) (filler f) 0)
    (i : ℕ) (k : Fin (M+1)) (t : TimeSlot) :
    flux X Y A i k t = match t with
      | none => stripeSign (widen h f) i k
      | some _ => 1 := by
  unfold flux
  refine (congrArg₂ (fun u v => crossRow u v i k) (hx.padded t).1 (hx.padded t).2).trans ?_
  rw [crossRow_eq,pad_xor]
  cases t with
  | none =>
    change stripeSign (pad h (fun j => false ^^ f j) (fun _ => false)) i k =
      stripeSign (widen h f) i k
    simp [widen]
  | some t =>
    have he : pad h (fun _ => false ^^ false) (fun _ => false) = fun _ => false := by
      funext j; unfold pad; split <;> rfl
    change stripeSign (pad h (fun _ => false ^^ false) (fun _ => false)) i k = 1
    rw [he]
    simp [stripeSign,paritySign]

theorem switch_gate (he : outcome Y' = opposite (outcome X')) (i : Fin (2*M))
    (ha : flux X Y i.castSucc i.val = flux X' Y' i.castSucc i.val)
    (hb : flux X Y i.succ i.val = flux X' Y' i.succ i.val)
    (hl : ∀ k t, X.2 ((i,k),t) = X'.2 ((i,k),t))
    (hr : ∀ k t, Y.2 ((i,k),t) = Y'.2 ((i,k),t))
    (k : Fin (M+1)) (t : TimeSlot) :
    observedBits Y (i,k) t = observedBits X (i,k) t := by
  have h : observedBits Y' (i,k) t = observedBits X' (i,k) t :=
    congrFun (congrFun (congrArg Prod.fst he) (i,k)) t
  have hn : readDiff X Y (i,k) t = readDiff X' Y' (i,k) t := by
    cases t <;> simp only [readDiff,readAt,hl,hr]
  symm
  rw [same_reading,hn]
  exact (congrArg₂ (· * ·) (congrFun (congrFun ha k) t)
    (congrFun (congrFun hb k) t)).trans ((same_reading _ _ _ _).mp h.symm)

theorem row_label (h : agreesRow X Y 0) : (outcome X).2 = (outcome Y).2 := by
  apply sign_inj
  rw [label_exact,label_exact]
  simp only [rowSign,lastBits,h _]

end
end RenewalQEC.Distance.Surface.Square
