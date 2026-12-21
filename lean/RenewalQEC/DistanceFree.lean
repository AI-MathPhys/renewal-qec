import RenewalQEC.DistanceEdgeRows

/-! # F.2. Agreement whenever one endpoint is quiet throughout -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}

def bits {I : Type} [Fintype I] (t : I → Bool) :=
  Finset.univ.filter (fun i => t i = true)

def axis (u v : Bool) : Boundary := if u then (v,false) else (false,v)

theorem axis_rep {z : EdgeVec m} (hz : FreeEnd z) :
    ∃ (u : Bool) (t : Places m → Bool), z = axis u ∘ t := by
  obtain ⟨u,h⟩ := hz
  refine ⟨u,fun i => anyDouble (!u) (z i),funext fun i => ?_⟩
  have hi := h i
  apply Prod.ext <;> cases u <;> simp [axis,anyDouble] at hi ⊢ <;> assumption

theorem bits_product (t : Places m → Bool) (f : Bool → ℝ) :
    ∏ i, f (t i) = f true ^ (bits t).card * f false ^ (2*m+1-(bits t).card) := by
  simpa only [Fintype.card_fin] using product_by_set (bits t) (fun i => f (t i)) (f true) (f false)
    (fun i hi => by simp [bits] at hi; exact congrArg f hi)
    (fun i hi => by simp [bits] at hi; exact congrArg f hi)

theorem bits_not (t : Places m → Bool) :
    (bits (fun i => !t i)).card = 2*m+1-(bits t).card := by
  rw [show bits (fun i => !t i) = Finset.univ \ bits t by ext i; simp [bits],
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]

theorem majority_margin {a b : ℝ} (hb : 0 < b) (ha : 2*b < a) {k j : ℕ} (hk : k < j) :
    2*(a^k*b^j) < b^k*a^j := by
  have ha0 : 0 < a := by linarith
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk.le
  have hi : 0 < i := by omega
  have he : 2*b^i < a^i := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [pow_succ,pow_succ]
    have hh := pow_le_pow_left₀ hb.le (by linarith : b ≤ a) r
    nlinarith only [mul_lt_mul_of_pos_left ha (pow_pos hb r),mul_le_mul_of_nonneg_right hh ha0.le]
  rw [pow_add,pow_add]
  nlinarith only [mul_lt_mul_of_pos_left he (show 0 < b^k*a^k by positivity)]

theorem toggle_axis (z : Bool) (b : Bool) :
    toggle z (axis z b) = axis z (!b) := by cases z <;> cases b <;> rfl

theorem toggle_score (a b c : ℝ) (z t : Bool) :
    edgePair a b c (toggle (!z) (axis z t)) = if t then c else b := by
  cases z <;> cases t <;> rfl

theorem axis_clean (K : ℕ) (u : Bool) (t : Places m → Bool) :
    let x := boundaryHist K (axis u ∘ t)
    let y := boundaryHist K (axis u ∘ fun i => !t i)
    clean x = clean y ∧ label y = !label x := by
  let x := boundaryHist K (axis u ∘ t)
  let y := boundaryHist K (axis u ∘ fun i => !t i)
  have he (i) : y i = move (flat K u) true (x i) := by
    simp only [x,y,boundaryHist,Function.comp_apply,move_odd,toggle_axis]
  have ht (i) : (y i).2 = !(x i).2 := by rw [he]; simp [move]
  constructor
  · apply Prod.ext
    · change (fun i : Fin (2*m) => (x 0).2 ^^ (x i.succ).2) = fun i => (y 0).2 ^^ (y i.succ).2
      funext i; rw [ht,ht]; simp
    · have hh : (fun i => (y i).1) = translate (fun _ => flat K u) (fun i => (x i).1) :=
        funext fun i => congrArg Prod.fst (he i)
      change diff (fun i => (x i).1) = diff (fun i => (y i).1)
      rw [hh,constant_diff]
  · exact ht 0

namespace Law
variable (P Q : Law K m p)

theorem axis_mass (u : Bool) (t : Places m → Bool) :
    P.edgeWeight (axis u ∘ t) = P.b^(bits t).card * P.a^(2*m+1-(bits t).card) := by
  change (∏ i, edgePair P.a P.b P.c (axis u (t i))) = _
  rw [bits_product t (fun b => edgePair P.a P.b P.c (axis u b))]
  cases u <;> rfl

theorem axis_low (u : Bool) (t : Places m → Bool) (hl : (bits t).card ≤ m) :
    let x := boundaryHist K (axis u ∘ t)
    P.opt (clean x) = label x := by
  let x := boundaryHist K (axis u ∘ t)
  by_cases hn : ∃ a, ∀ i, (axis u ∘ t) i = (a,a)
  · obtain ⟨a,h⟩ := hn
    have he : x = fun _ => boundaryWord K (a,a) := funext fun i => congrArg (boundaryWord K) (h i)
    change P.opt (clean x) = label x
    rw [he,P.constant_opt]
    change false = (a ^^ a); simp
  apply P.opt_right
  have hg : P.edgeWeight (toggle (!u) ∘ axis u ∘ t) ≤ P.edgeWeight (toggle u ∘ axis u ∘ t) := by
    apply Finset.prod_le_prod
    · intro i _
      simp only [Function.comp_apply,toggle_score]
      split <;> first | exact P.hb.le | exact P.hc.le
    intro i _
    simp only [Function.comp_apply,toggle_score,toggle_axis]
    have hc : P.c ≤ P.a := by linarith [P.ha,P.hc',P.hp]
    cases u <;> cases t i <;> first | exact hc | exact le_rfl
  have he : P.edgeWeight (toggle u ∘ axis u ∘ t) =
      P.b^(2*m+1-(bits t).card) * P.a^(bits t).card := by
    rw [show toggle u ∘ axis u ∘ t = axis u ∘ (fun i => !t i) from funext fun i => toggle_axis _ _,
      axis_mass,bits_not,Nat.sub_sub_self (by omega : (bits t).card ≤ 2*m+1)]
  rw [P.edge_flip _ hn]
  apply lt_of_lt_of_le _ (P.same_low _)
  rw [P.edge_mass,P.axis_mass]
  have h2 := majority_margin P.hb (by linarith [P.ha,P.hb'] : 2*P.b < P.a)
    (by omega : (bits t).card < 2*m+1-(bits t).card)
  rw [mul_comm (P.a ^ _),← he] at h2
  cases u <;> simp only [Bool.not_true,Bool.not_false] at hg h2 <;> linarith

theorem axis_error (u : Bool) (t : Places m → Bool) :
    let x := boundaryHist K (axis u ∘ t)
    P.opt (clean x) ≠ label x ↔ m < (bits t).card := by
  by_cases h : (bits t).card ≤ m
  · exact iff_of_false (not_not.mpr (P.axis_low _ _ h)) (not_lt.mpr h)
  obtain ⟨he,hl⟩ := axis_clean K u t
  dsimp only
  rw [he,P.axis_low u (fun i => !t i) (by rw [bits_not]; omega),hl]
  simp [show m < (bits t).card by omega]

theorem opt_can {x : Pattern K m} (hl : ∀ i, live (x i))
    (h : P.opt (clean x) ≠ label x) : CanFlip x := by
  have he : P.tab (clean x) (label x) ≤ P.tab (clean x) (!label x) :=
    le_of_not_gt (fun ht => h (P.opt_right x ht))
  have hf := ((P.mass_pos _).mpr hl).trans_le ((P.same_low _).trans he)
  have hg := P.shifted_score x true
  rw [Bool.true_xor] at hg
  rw [hg] at hf
  by_contra hn
  refine hf.not_ge (Finset.sum_nonpos fun u _ => le_of_not_gt fun hu => ?_)
  exact hn ⟨u,(P.mass_pos (move u true ∘ x)).mp hu⟩

theorem disputed {x : Pattern K m} (hl : ∀ i, live (x i)) (h : P.opt (clean x) ≠ Q.opt (clean x)) :
    ∃ z, x = boundaryHist K z ∧ MixedEnds z := by
  have hc : CanFlip x := by
    by_cases he : P.opt (clean x) = label x
    · exact Q.opt_can hl (fun g => h (he.trans g.symm))
    exact P.opt_can hl he
  have hh (f : Prop) (ha : P.opt (clean x) ≠ label x ↔ f)
      (hb : Q.opt (clean x) ≠ label x ↔ f) : False := by
    apply h
    have he := ha.trans hb.symm
    revert he; cases P.opt (clean x) <;> cases Q.opt (clean x) <;> cases label x <;> decide
  rcases orbit_cases P.posK hl hc with h1|⟨u,e,R,hi,hr,ht,hx⟩
  · obtain ⟨z,rfl⟩ := (onEdge_iff _).mp h1
    refine ⟨z,rfl,?_⟩
    by_contra hn
    obtain ⟨w,t,rfl⟩ := axis_rep ((free_not_mixed z).mpr hn)
    exact hh _ (P.axis_error w t) (Q.axis_error w t)
  · subst x; exact (hh _ (P.spoke_error hi hr ht) (Q.spoke_error hi hr ht)).elim

end Law


end
end RenewalQEC.Distance
