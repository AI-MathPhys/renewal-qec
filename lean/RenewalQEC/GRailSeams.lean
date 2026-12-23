import RenewalQEC.GRailPhase

/-! # G.5. Turns between copies and boundary transitions -/
namespace RenewalQEC.Distance.Surface.Square.Rail
noncomputable section
open Real Finset
open scoped Classical
variable {m M : ℕ} {c : Choice m} (R : Rail c M)

theorem turn {J : Fin (2*M)} {z : R.Slot} (he : R.index z = J.val)
    (h : z.2.val+1 = R.n) (hn : z.1.val+1 < 2*R.pairs) : seam R.plan c J := by
  let v : R.Slot := (⟨z.1.val+1,hn⟩,⟨0,R.pos⟩)
  have hv : R.index v = J.succ.val := by
    simp only [v,index,Fin.val_succ,Nat.succ_mul] at *
    omega
  have hl : R.plan.row J.castSucc = some (z.1,R.sample z) := R.selects he
  have hr : R.plan.row J.succ = some (v.1,R.sample v) := R.selects hv
  have hg : R.plan.gate J = R.contact z := R.reads he
  rw [contact,dif_neg (by omega)] at hg
  have ht := R.band v
  have hs := R.span
  have hp := R.phase
  have h0 := R.band z
  refine ⟨hg,?_,?_⟩
  · change R.markEdge _ = _
    rw [markEdge,decide_eq_false_iff_not]
    simp only [Fin.val_succ] at hv
    omega
  unfold index at he
  unfold aligned at hp
  by_cases hu : z.1.val%2 = 0
  · have hv' : v.1.val%2 ≠ 0 := by simp only [v]; omega
    have h1 : R.sample z = c.1.2 := by simp only [sample,if_pos hu,Fin.ext_iff]; omega
    have h2 : R.sample v = c.1.2 := by
      apply Fin.ext
      simp only [sample,if_neg hv']
      exact Nat.sub_zero _
    rw [h1] at hl
    rw [h2] at hr
    have hm := R.forward hu
    have ha : aligned m M c.1.2.val J.val := by unfold aligned; omega
    exact ⟨c.2.2,.inr (.inr ⟨_,hl,ha,rfl⟩),.inr (.inr ⟨_,hr,ha,rfl⟩)⟩
  have hv' : v.1.val%2 = 0 := by simp only [v]; omega
  have h1 : R.sample z = c.1.1 := by simp only [sample,if_neg hu,Fin.ext_iff]; omega
  have h2 : R.sample v = c.1.1 := by
    rw [Fin.ext_iff]; simp only [sample,if_pos hv',v,Nat.add_zero]
  rw [h1] at hl
  rw [h2] at hr
  have hm := R.backward hu
  have ha : aligned m M (low c.1.1) J.val := by unfold aligned low; split <;> omega
  exact ⟨c.2.1,.inr (.inl ⟨_,hl,ha,rfl⟩),.inr (.inl ⟨_,hr,ha,rfl⟩)⟩

theorem final_turn {J : Fin (2*M)} {z : R.Slot} (he : R.index z = J.val)
    (h : z.2.val+1 = R.n) (hn : z.1.val+1 = 2*R.pairs) :
    transition R.plan c J := by
  have hs := R.span
  have hp := R.phase
  have hl : R.plan.row J.castSucc = some (z.1,R.sample z) := R.selects he
  have hu : z.1.val%2 ≠ 0 := by omega
  have h1 : R.sample z = c.1.1 := by simp only [sample,if_neg hu,Fin.ext_iff]; omega
  rw [h1] at hl
  have hm := R.backward hu
  unfold index at he
  unfold aligned at hp
  have ha : aligned m M (low c.1.1) J.val := by unfold aligned low; split <;> omega
  have hd : J.val+1 = R.finish := by
    unfold finish
    rw [← hn,Nat.succ_mul z.1.val R.n]
    omega
  refine ⟨decide_eq_true (.inr hd),.inr ⟨.inr (.inl ⟨_,hl,ha,rfl⟩),
    .inl ⟨R.skip_row _ (.inr hd.ge),rfl⟩⟩⟩


end
end RenewalQEC.Distance.Surface.Square.Rail
