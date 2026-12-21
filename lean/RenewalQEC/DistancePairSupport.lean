import RenewalQEC.DistancePairLeading

/-! # Supplement A.6. Only single increments on the last check can compete -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace LinearPair


variable {K : ℕ}


def conflict (t : Time K) : Rec K :=
  ((false,true),(flat K false,stepMask K t.val))

def siteOnly (t : Time K) : Hist K := (none,none,some (some t),∅)
def pairOnly (t : Time K) : Hist K := (none,none,none,{t})

def selected (t : Time K) (d : Bool) := if d then pairOnly t else siteOnly t

def canLose (y : Rec K) : Bool := !y.1.1 || y.1.2

theorem regular_choice (y : Rec K) : regular y (canLose y) := by
  rcases y with ⟨⟨_|_,_|_⟩,z⟩ <;> simp [regular,canLose]

theorem distinct (K : ℕ) : Function.Injective (conflict (K := K)) := by
  intro t s h
  have he : stepMask K t.val = stepMask K s.val := congrArg (fun y => y.2.2) h
  have hu := congrArg (fun u : Mask K => support (u,true)) he
  simp only [step_support,Finset.singleton_inj] at hu
  exact hu

theorem selected_record (hk : 0 < K) (t : Time K) (d : Bool) :
    observe (selected t d) = (conflict t,d) ∧ degree (selected t d) = 1 := by
  have hz (u : Mask K) : mx (flat K false) u = u := by funext; simp [mx,flat]
  cases d <;> simp [selected,siteOnly,pairOnly,degree,observe,state,pair_single,
    pair_empty hk,conflict,hz,(mx_const _).1]

theorem one_fault {x : Hist K} (h : degree x = 1) :
    (∃ t, x = pairOnly t) ∨ (∃ u, x = (some u,none,none,∅)) ∨
    (∃ u, x = (none,some u,none,∅)) ∨ (∃ u, x = (none,none,some u,∅)) := by
  rcases x with ⟨a,b,c,F⟩
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;> simp [degree] at h
  · obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp h
    exact Or.inl ⟨t,rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨c,by rw [h]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨b,by rw [h]⟩))
  all_goals first | omega | exact Or.inr (Or.inl ⟨_,by rw [h]⟩)

theorem competitor (hk : 0 < K) {x : Hist K} (h : degree x = 1) (y : Rec K) (d : Bool)
    (he : observe x = (y,d)) (hd : d = canLose y ∨ y.1 = (false,true)) :
    ∃ t, y = conflict t ∧ x = selected t d := by
  rcases one_fault h with ⟨t,rfl⟩|⟨_|t,rfl⟩|⟨_|t,rfl⟩|⟨_|t,rfl⟩
  · have hg : observe (pairOnly t) = (conflict t,true) := (selected_record hk t true).1
    rw [hg,Prod.mk.injEq] at he
    exact ⟨t,he.1.symm,by rw [← he.2]; rfl⟩
  · simp [observe,state,pair_empty hk] at he
    obtain ⟨rfl,rfl⟩ := he; simp [canLose] at hd
  · simp [observe,state,pair_empty hk] at he
    obtain ⟨rfl,rfl⟩ := he; simp [canLose] at hd
  · simp [observe,state,pair_empty hk] at he
    obtain ⟨rfl,rfl⟩ := he; simp [canLose] at hd
  · simp [observe,state,pair_empty hk] at he
    obtain ⟨rfl,rfl⟩ := he; simp [canLose] at hd
  · simp [observe,state,pair_empty hk] at he
    obtain ⟨rfl,rfl⟩ := he; simp [canLose] at hd
  · have hg : observe (siteOnly t) = (conflict t,false) := (selected_record hk t false).1
    rw [siteOnly] at hg
    rw [hg,Prod.mk.injEq] at he
    exact ⟨t,he.1.symm,by rw [← he.2]; rfl⟩

theorem conflict_sum (hk : 0 < K) (t : Time K) (w : ℝ) (d : Bool) :
    (∑ x, coeff w x (conflict t) d) = if d then 1/2 else rate w t := by
  rw [Fintype.sum_eq_single (selected t d)]
  · rw [coeff,if_pos ⟨(selected_record hk t d).2,(selected_record hk t d).1⟩]
    cases d <;> simp [amplitude,selected,siteOnly,pairOnly,factor,quietMass]
  · intro x hx
    refine if_neg fun h => ?_
    obtain ⟨u,hu,he⟩ := competitor hk h.1 _ _ h.2 (Or.inr rfl)
    exact hx (by rw [he,distinct K hu])

theorem other_sum (hk : 0 < K) (w : ℝ) (y : Rec K) (hy : ¬∃ t, y = conflict t) :
    (∑ x, coeff w x y (canLose y)) = 0 := by
  refine Finset.sum_eq_zero fun x _ => if_neg fun h => ?_
  obtain ⟨u,hu,_⟩ := competitor hk h.1 _ _ h.2 (Or.inl rfl)
  exact hy ⟨u,hu⟩

end LinearPair

end
end RenewalQEC.Distance
