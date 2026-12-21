import RenewalQEC.DistanceSpoke

/-! # F.2–3. Scores on the four endpoint words -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}

abbrev EdgeVec (m : ℕ) := Places m → Boundary
def toggle (t : Bool) (z : Boundary) : Boundary :=
  if t then (!z.1,z.2) else (z.1,!z.2)

def jointFlip (z : Boundary) : Boundary := (!z.1,!z.2)

def edgePair (a b c : ℝ) (z : Boundary) := if z.1 = z.2 then (if z.1 then c else a) else b

def anyDouble (t : Bool) (z : Boundary) := if t then z.2 else z.1

def MixedEnds (z : EdgeVec m) := (∃ i, (z i).1) ∧ (∃ i, (z i).2)

def FreeEnd (z : EdgeVec m) := ∃ t, ∀ i, anyDouble t (z i) = false

theorem free_not_mixed (z : EdgeVec m) : FreeEnd z ↔ ¬ MixedEnds z := by
  simp only [FreeEnd,MixedEnds,Bool.exists_bool,anyDouble,Bool.false_eq_true,↓reduceIte]
  constructor
  · rintro (h|h) ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    · simp [h] at hi
    · simp [h] at hj
  · intro h
    by_cases hh : ∃ i, (z i).1
    · right; simpa using (show ¬ ∃ i, (z i).2 from fun g => h ⟨hh,g⟩)
    · left; simpa using hh

theorem move_odd (K : ℕ) (t : Bool) (z : Boundary) :
    move (flat K t) true (boundaryWord K z) = boundaryWord K (toggle t z) := by
  rcases z with ⟨_|_,_|_⟩ <;> cases t <;> rfl

theorem move_even (K : ℕ) (z : Boundary) :
    move (flat K true) false (boundaryWord K z) = boundaryWord K (jointFlip z) := by
  rcases z with ⟨_|_,_|_⟩ <;> rfl

theorem move_zero (z : Site K) : move (flat K false) false z = z := by
  apply Prod.ext
  · funext i; simp [move,mx,flat]
  · simp [move]

theorem complement_live (hk : 0 < K) {u : Mask K} (h : u ≠ flat K false)
    (g : u ≠ flat K true) (z : EdgeVec m)
    (hw : ∀ i, live (move u true (boundaryWord K (z i)))) :
    ∃ a, ∀ i, z i = (a,a) := by
  have he (i) : (z i).1 = (z i).2 := by
    have hi := hw i
    by_contra hn
    have hh : ((z i).1 ^^ (z i).2) = true := by simpa using hn
    have hg := flat_bad u (z i).1 h g (1:ℝ) 1 1 1
    simp only [move,boundaryWord,live,hh,Bool.true_xor,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte] at hi
    rcases hi with hi|hi <;> simp [site,hi,flat_ne hk] at hg
  have ho (i) : mx u (flat K (z i).1) ∈ singles K := by
    have hi := hw i
    simpa [move,boundaryWord,live,← he i] using hi
  refine ⟨(z 0).1,fun i => ?_⟩
  have hh : (z i).1 = (z 0).1 := by
    by_contra hn
    have h1 := ho i
    have h2 := ho 0
    have hf : ¬∃ t, u = flat K t := by rintro ⟨_|_,he'⟩; exact h he'; exact g he'
    generalize (z i).1 = a at hn h1
    generalize (z 0).1 = b at hn h2
    cases a <;> cases b <;> simp [(mx_const u).1,(mx_const u).2] at hn h1 h2
    · exact hf (opposite_single hk u h1 h2)
    · exact hf (opposite_single hk u h2 h1)
  exact Prod.ext hh ((he i).symm.trans hh)

namespace Law
variable (P Q : Law K m p)

def edgeWeight (z : EdgeVec m) := ∏ i, edgePair P.a P.b P.c (z i)

theorem edge_site (z : Boundary) :
    P.prob (boundaryWord K z) = edgePair P.a P.b P.c z := by
  rcases z with ⟨_|_,_|_⟩ <;> simp [prob,boundaryWord,site,single,edgePair,flat_ne P.posK]

theorem edge_mass (z : EdgeVec m) : iidMass P.prob (boundaryHist K z) = P.edgeWeight z :=
  Finset.prod_congr rfl fun _ _ => P.edge_site _

theorem edge_pos (z : EdgeVec m) : 0 < P.edgeWeight z := by
  apply Finset.prod_pos
  intro i _
  unfold edgePair; split_ifs <;> first | exact P.posA | exact P.hb | exact P.hc

theorem same_low (x : Pattern K m) :
    iidMass P.prob x ≤ P.tab (clean x) (label x) := by
  have h := P.shifted_score x false
  simp only [Bool.false_xor] at h
  rw [h]
  apply le_trans _ (Finset.single_le_sum (fun _ _ => Finset.prod_nonneg fun _ _ =>
    P.prob_nn _) (Finset.mem_univ (flat K false)))
  simp only [iidMass,move_zero,le_refl]

theorem edge_flip (z : EdgeVec m) (hn : ¬ ∃ a, ∀ i, z i = (a,a)) :
    let x := boundaryHist K z
    P.tab (clean x) (!label x) =
      P.edgeWeight (toggle false ∘ z) + P.edgeWeight (toggle true ∘ z) := by
  have h := P.shifted_score (boundaryHist K z) true
  simp only [Bool.true_xor] at h
  dsimp only
  rw [h,sum_flats P.posK]
  · simp only [boundaryHist,Function.comp_apply,move_odd,edge_site,edgeWeight]
  · intro u hf ht
    by_contra hne
    apply hn
    apply complement_live P.posK hf ht z
    intro i
    apply (P.prob_live _).mp
    exact (P.prob_nn _).lt_of_ne fun he => hne (Finset.prod_eq_zero (Finset.mem_univ i) he.symm)

theorem edge_same (z : EdgeVec m) (hn : ¬ ∃ a, ∀ i, z i = a) :
    let x := boundaryHist K z
    P.tab (clean x) (label x) = P.edgeWeight z + P.edgeWeight (jointFlip ∘ z) := by
  have h := P.shifted_score (boundaryHist K z) false
  simp only [Bool.false_xor] at h
  dsimp only
  rw [h,sum_flats P.posK]
  · simp only [boundaryHist,Function.comp_apply,move_zero,move_even,edge_site,edgeWeight]
  · intro u hf ht
    have hh : ∀ i, move u true (boundaryWord K (toggle false (z i))) =
        move u false (boundaryWord K (z i)) := by
      intro i
      generalize z i = a
      rcases a with ⟨_|_,_|_⟩ <;> rfl
    by_contra hne
    have hh' : ∀ i, live (move u true (boundaryWord K ((toggle false ∘ z) i))) := by
      intro i
      rw [Function.comp_apply,hh]
      apply (P.prob_live _).mp
      exact (P.prob_nn _).lt_of_ne fun he => hne (Finset.prod_eq_zero (Finset.mem_univ i) he.symm)
    obtain ⟨a,ha⟩ := complement_live P.posK hf ht _ hh'
    apply hn
    refine ⟨(a,!a),fun i => ?_⟩
    have hi := ha i
    simpa [toggle] using congrArg (toggle false) hi

end Law


end
end RenewalQEC.Distance
