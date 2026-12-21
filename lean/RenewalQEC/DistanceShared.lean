import RenewalQEC.DistanceFree

/-! # F.2. A common rule on the full experiment

Where both oracles agree, use their decision. Otherwise compare the best
individual history under each law supporting its own decision. Every loss
added by the common decoder then has a witness of at least equal mass.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}

theorem decision_sum (P : Site K → ℝ) (n : ℕ) (g : Record K n → Bool) :
    risk (experiment P 0 n) (deterministicDecoder g) = ∑ x : Fin (n+1) → Site K, if g (clean x) = label x then 0 else iidMass P x := by
  let f (s : Fin n → Bool) (b : Bool) (x : Chain K n) (y : Fin n → Mask K) :=
    if g (s,y) = b then 0 else history P 0 (s,y) b x
  rw [risk,Fintype.sum_prod_type,← (unpack K n).sum_comp,Fintype.sum_prod_type,
    ← (terminalEquiv n).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ y, ∑ b, ∑ x, f s b x y := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : g (s,y) = b
      · simp [f,h,deterministicDecoder]
      · simp [f,h,Ne.symm h,deterministicDecoder,experiment]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_eq_single (diff x)]
      · have hu : (fun i => (unpack K n (terminalEquiv n (s,b),x) i).2) = terminalEquiv n (s,b) := rfl
        unfold iidMass clean label f
        rw [hu, Equiv.symm_apply_apply]
        change _ = if g (s,diff x) = b then 0 else
          prior P (terminalEquiv n (s,b)) x
        simp [history,clean_channel]
      · intro y hy; simp [f,history,noiseless,Ne.symm hy]

theorem boundary_inj (hk : 0 < K) : Function.Injective (boundaryHist (m := m) K) := by
  intro x y h
  exact funext fun i => boundary_injective hk (congrFun h i)

theorem opposite_edges (hk : 0 < K) {x y : EdgeVec m}
    (he : clean (boundaryHist K x) = clean (boundaryHist K y))
    (hl : label (boundaryHist K y) ≠ label (boundaryHist K x)) :
    ∃ t, y = toggle t ∘ x := by
  let a := boundaryHist K x
  let b := boundaryHist K y
  obtain ⟨u,hu⟩ := shift_prefix he
  have h0 : u = flat K ((x 0).1 ^^ (y 0).1) := mx_of_eq (hu 0).symm
  have hd : label b = !label a := by
    change label b ≠ label a at hl
    revert hl; cases label a <;> cases label b <;> decide
  refine ⟨(x 0).1 ^^ (y 0).1,funext fun i => boundary_injective hk ?_⟩
  rw [Function.comp_apply,← move_odd]
  apply Prod.ext
  · exact h0 ▸ hu i
  · have hi : (b i).2 = !(a i).2 := by
      change (fun k => (b k).2) i = !((fun k => (a k).2) i)
      change clean a = clean b at he
      rw [← terminal_recover b,← he,hd,terminal_flip,terminal_recover]
    simpa only [move,Bool.true_xor] using hi

namespace Law
variable (P Q : Law K m p)

def winner (y : Row K m) (x : Pattern K m) :=
  if clean x = y ∧ label x = P.opt y then iidMass P.prob x else 0

def best (y : Row K m) := Finset.univ.sup' Finset.univ_nonempty (P.winner y)
def common (y : Row K m) := if P.best y < Q.best y then Q.opt y else P.opt y

theorem winner_le (x : Pattern K m) (h : P.opt (clean x) = label x) :
    iidMass P.prob x ≤ P.best (clean x) := by
  have ht : P.winner (clean x) x = iidMass P.prob x := if_pos ⟨rfl,h.symm⟩
  exact ht.ge.trans (Finset.le_sup' (P.winner _) (Finset.mem_univ _))

theorem best_support {y : Row K m} (h : 0 < P.best y) :
    ∃ x, clean x = y ∧ label x = P.opt y ∧ (∀ i, live (x i)) ∧ P.best y = iidMass P.prob x := by
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (P.winner y)
  have hh : P.best y = P.winner y x := hx
  rw [winner] at hh
  split at hh
  · rename_i he
    exact ⟨x,he.1,he.2,(P.mass_pos x).mp (h.trans_eq hh),hh⟩
  · exact False.elim (h.ne hh.symm)

def regretAt (g : Row K m → Bool) (x : Pattern K m) :=
  if g (clean x) ≠ label x ∧ P.opt (clean x) = label x then iidMass P.prob x else 0

theorem excess_le (g : Row K m → Bool) :
    risk P.tab (deterministicDecoder g) - bayesRisk P.tab ≤ ∑ x, P.regretAt g x := by
  rw [← optimal_zero P.tab]
  change risk (experiment P.prob 0 (2*m)) _ - risk (experiment P.prob 0 (2*m))
    (deterministicDecoder P.opt) ≤ _
  rw [decision_sum,decision_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hn : 0 ≤ iidMass P.prob x := Finset.prod_nonneg fun _ _ => P.prob_nn _
  unfold regretAt
  split_ifs <;> first | linarith | tauto

def tracks (g : Row K m → Bool) := ∀ y, g y ≠ P.opt y → P.opt y ≠ Q.opt y ∧ P.best y ≤ Q.best y

theorem common_tracks : P.tracks Q (P.common Q) ∧ Q.tracks P (P.common Q) := by
  constructor <;> intro y hy <;> unfold common at hy <;> split at hy
  · rename_i h; exact ⟨Ne.symm hy,h.le⟩
  · contradiction
  · contradiction
  · rename_i h; exact ⟨Ne.symm hy,le_of_not_gt h⟩

theorem competing {g : Row K m → Bool} (hg : P.tracks Q g) {x : Pattern K m}
    (h : 0 < P.regretAt g x) :
    ∃ z, x = boundaryHist K z ∧ MixedEnds z ∧
      ∃ t, P.regretAt g x ≤ Real.sqrt (P.edgeWeight z * Q.edgeWeight (toggle t ∘ z)) := by
  have he := h
  unfold regretAt at he
  split at he
  · rename_i ht
    obtain ⟨h1,h2⟩ := hg (clean x) (by rw [ht.2]; exact ht.1)
    have hu := (P.winner_le x ht.2).trans h2
    obtain ⟨y,hy,hl,hl',hw⟩ := Q.best_support (he.trans_le hu)
    obtain ⟨z,rfl,hz⟩ := P.disputed Q ((P.mass_pos _).mp he) h1
    obtain ⟨w,rfl,_⟩ := P.disputed Q hl' (by rw [hy]; exact h1)
    obtain ⟨t,rfl⟩ := opposite_edges P.posK hy.symm (by rw [hl,← ht.2]; exact Ne.symm h1)
    rw [hw,P.edge_mass,Q.edge_mass] at hu
    refine ⟨z,rfl,hz,t,?_⟩
    rw [regretAt,if_pos ht,P.edge_mass]
    exact (min_eq_left hu).ge.trans (min_le_root (P.edge_pos _).le (Q.edge_pos _).le)
  · exact False.elim (lt_irrefl _ he)

end Law


end
end RenewalQEC.Distance
