import RenewalQEC.GExactStability

/-! # C.1. The entire supported fiber of a nonconstant endpoint record. -/
namespace RenewalQEC.Distance
noncomputable section
open Finset
open scoped Classical
variable {K m : ℕ} {p : ℝ}

def fiberClass (r : Row K m) (l : Bool) :=
  univ.filter fun y : Pattern K m => clean y = r ∧ (∀ i, live (y i)) ∧ label y = l

theorem flat_lift {z : EdgeVec m} (hk : 0 < K) (hn : ¬ ∃ a, ∀ i, z i = a)
    {u : Mask K} {b : Bool} (hl : ∀ i, live (move u b (boundaryWord K (z i)))) :
    ∃ t, u = flat K t := by
  by_contra h
  have hf : u ≠ flat K false := fun g => h ⟨_,g⟩
  have ht : u ≠ flat K true := fun g => h ⟨_,g⟩
  apply hn
  cases b
  · have hl' : ∀ i, live (move u true (boundaryWord K ((toggle false ∘ z) i))) := by
      intro i
      have hh : move u true (boundaryWord K (toggle false (z i))) =
          move u false (boundaryWord K (z i)) := by
        generalize z i = a
        rcases a with ⟨_|_,_|_⟩ <;> rfl
      rw [Function.comp_apply,hh]
      exact hl i
    obtain ⟨a,ha⟩ := complement_live hk hf ht _ hl'
    refine ⟨toggle false (a,a),fun i => ?_⟩
    rw [← ha i]
    simp [toggle]
  · obtain ⟨a,ha⟩ := complement_live hk hf ht _ hl
    exact ⟨_,ha⟩

theorem Law.class_lifts (P : Law K m p) (z : EdgeVec m) (hn : ¬ ∃ a, ∀ i, z i = a)
    (l : Bool) :
    let x := boundaryHist K z
    fiberClass (clean x) l =
      univ.image (fun t => move (flat K t) (l ^^ label x) ∘ x) := by
  let x := boundaryHist K z
  ext y
  simp only [fiberClass,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨he,hl,rfl⟩
    obtain ⟨u,hu⟩ := shift_prefix he.symm
    have hy : y = move u (label y ^^ label x) ∘ x := by
      funext i
      refine Prod.ext (hu i) ?_
      change (fun j => (y j).2) i = ((label y ^^ label x) ^^ (fun j => (x j).2) i)
      rw [← terminal_recover y,← terminal_recover x,show clean y = clean x from he]
      cases i using Fin.cases <;> simp [terminalEquiv]
    obtain ⟨t,rfl⟩ := flat_lift P.posK hn (u := u) (b := label y ^^ label x)
      (fun i => (congrArg live (congrFun hy i)).mp (hl i))
    exact ⟨t,hy.symm⟩
  rintro ⟨t,rfl⟩
  refine ⟨?_,?_,?_⟩
  · have cancel (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) := by
      cases a <;> cases b <;> cases c <;> rfl
    apply Prod.ext
    · funext i
      exact cancel (l ^^ label x) (x 0).2 (x i.succ).2
    · funext i j
      exact cancel t ((x i.castSucc).1 j) ((x i.succ).1 j)
  · have he (w : EdgeVec m) : ∀ i, live (boundaryWord K (w i)) :=
      (P.mass_pos (boundaryHist K w)).mp (by rw [P.edge_mass]; exact P.edge_pos w)
    generalize (l ^^ label (boundaryHist K z)) = b
    intro i
    cases b <;> cases t <;> simp only [Function.comp_apply,boundaryHist,move_zero,move_odd,move_even]
    · exact he z i
    · exact he (jointFlip ∘ z) i
    · exact he (toggle false ∘ z) i
    · exact he (toggle true ∘ z) i
  · simp [label,terminalEquiv,move]

theorem Law.two_lifts (P : Law K m p) (z : EdgeVec m) (hn : ¬ ∃ a, ∀ i, z i = a)
    (l : Bool) : (fiberClass (clean (boundaryHist K z)) l).card = 2 := by
  rw [P.class_lifts z hn l,card_image_of_injective]
  · simp
  intro a b h
  have hh := congrFun (congrArg Prod.fst (congrFun h 0)) ⟨0,P.posK⟩
  simpa [move,mx,flat] using hh

theorem Law.four_lifts (P : Law K m p) (z : EdgeVec m) (hn : ¬ ∃ a, ∀ i, z i = a) :
    (univ.filter fun y : Pattern K m =>
      clean y = clean (boundaryHist K z) ∧ ∀ i, live (y i)).card = 4 := by
  let f := fiberClass (clean (boundaryHist K z))
  have h : (univ.filter fun y : Pattern K m =>
      clean y = clean (boundaryHist K z) ∧ ∀ i, live (y i)) = f false ∪ f true := by
    ext y
    cases hl : label y <;> simp [f,fiberClass,hl]
  have hd : Disjoint (f false) (f true) := by
    rw [disjoint_left]
    exact fun _ h1 h2 => Bool.false_ne_true
      (((mem_filter.mp h1).2.2.2).symm.trans (mem_filter.mp h2).2.2.2)
  rw [h,card_union_of_disjoint hd]
  change (fiberClass _ _).card + (fiberClass _ _).card = _
  rw [P.two_lifts z hn,P.two_lifts z hn]

end
end RenewalQEC.Distance
