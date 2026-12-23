import RenewalQEC.GConnector

/-! # G.5. Attainability of arbitrary measured records

Take all earlier data bits zero, pay for the noisy check bits directly,
and solve each next row for the exact terminal syndrome. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m : ℕ} {p v q r : ℝ}

theorem row_surjective (i : ℕ) (a : Ends m) :
    ∃ x : Axis m → Bool, stripe x i = a := by
  obtain ⟨x,he,ho⟩ := (connector a a).mpr rfl
  refine ⟨x,?_⟩
  have hx : stripe x i = stripe x (i%2) := by
    have h (j : Axis m) : groupAt i j = groupAt (i%2) j := by
      apply Fin.ext
      simp only [groupAt,Nat.mod_mod]
    funext k
    unfold stripe stripeSign
    apply congrArg encode
    exact prod_congr rfl fun j _ => by rw [h j]
  rw [hx]
  rcases (show i%2=0 ∨ i%2=1 by omega) with h|h
  · rw [h,he]
  · rw [h,ho]

def terminalRow (m : ℕ) (b : Bool) (j : Axis m) := if j = 0 then b else false

theorem prescribed (o : Out m) :
    ∃ x : Pos m → Bool, topBit x = o.2 ∧
      ∀ g, encode (checkSign x g) = o.1 g none := by
  choose solve hs using (row_surjective (m := m))
  let step (i : Fin (2*m)) (z : Axis m → Bool) :=
    solve i.val (fun k => stripe z i.val k ^^ o.1 (i,k) none)
  let rows : Axis m → Axis m → Bool :=
    Fin.induction (terminalRow m o.2) step
  let x (u : Pos m) := rows u.1 u.2
  refine ⟨x,?_,?_⟩
  · change encode (∏ j : Axis m, paritySign (terminalRow m o.2 j)) = o.2
    have he (j : Axis m) : paritySign (terminalRow m o.2 j) =
        if j = 0 then paritySign o.2 else 1 := by
      rw [terminalRow]
      split <;> rfl
    simp only [he,prod_ite_eq',mem_univ,ite_true]
    cases o.2 <;> norm_num [encode,paritySign]
  rintro ⟨i,k⟩
  have he : stripe (rows i.succ) i.val k =
      (stripe (rows i.castSucc) i.val k ^^ o.1 (i,k) none) :=
    congrFun (hs i.val (fun k => stripe (rows i.castSucc) i.val k ^^ o.1 (i,k) none)) k
  apply sign_inj
  rw [decode (check_unit _ _)]
  change stripeSign (rows i.castSucc) i.val k * stripeSign (rows i.succ) i.val k = _
  rw [← stripe_exact,← stripe_exact,he,paritySign_xor,← mul_assoc,paritySign_sq,one_mul]

theorem attainable (h : Params p v q r) (hq : q ∈ Set.Ioo (0:ℝ) 1) (o : Out m) :
    0 < mass p v q r o := by
  obtain ⟨x,ht,he⟩ := prescribed o
  let s : Trial m := (fun u => (flat 2 false,x u),fun i => o.1 i.1 (some i.2))
  have ho : outcome s = o := by
    refine Prod.ext (funext fun g => funext fun t => ?_) ht
    cases t with
    | none => exact he g
    | some t =>
      change encode (checkSign (fun _ => false) g * paritySign (o.1 g (some t))) = _
      have hh : checkSign (fun _ => false) g = 1 := by simp [checkSign,piece,paritySign]
      rw [hh,one_mul]
      cases o.1 g (some t) <;> norm_num [encode,paritySign]
  have hs : 0 < raw p v q r s := by
    refine mul_pos (prod_pos fun u _ => ?_) (prod_pos fun i _ => ?_)
    · have ha : allowed (s.1 u).1 := .inl (.inl rfl)
      unfold localLaw
      split
      · exact (measured_support (valid_center h.recur) h.late _).mpr ha
      exact (measured_support h.bulk h.late _).mpr ha
    · unfold bern; split
      · exact hq.1
      · exact sub_pos.mpr hq.2
  have hv : 0 < restricted p v q r o s := by rw [restricted,if_pos ho]; exact hs
  exact hv.trans_le (single_le_sum (f := restricted p v q r o)
    (fun _ _ => ite_nonneg (raw_nonneg h _) le_rfl) (mem_univ s))

end
end RenewalQEC.Distance.Surface.Square
