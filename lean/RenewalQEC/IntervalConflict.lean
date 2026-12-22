import RenewalQEC.IntervalTypes

/-! # From endpoint histograms to a lower bound against every randomized rule -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology

variable {K m : ℕ} {p : ℝ} {V : Set ℝ}

theorem anchored (hk : 0 < K) : Function.Injective
    (fun z : EdgeVec m => (clean (boundaryHist K z),z 0)) := by
  intro z w h
  have he : clean (boundaryHist K z) = clean (boundaryHist K w) := congrArg Prod.fst h
  have hz : z 0 = w 0 := congrArg Prod.snd h
  have ht : label (boundaryHist K z) = label (boundaryHist K w) :=
    congrArg (fun a => (boundaryWord K a).2) hz
  have hb := anchored_injective (K := K) (n := 2*m)
    (a₁ := fun i => (boundaryHist K z i).1) (a₂ := fun i => (boundaryHist K w i).1)
    (Prod.ext (congrArg (fun a => (boundaryWord K a).1) hz) (show (clean (boundaryHist K z)).2 = (clean (boundaryHist K w)).2 from congrArg Prod.snd he))
  have hu : (fun i => (boundaryHist K z i).2) = fun i => (boundaryHist K w i).2 := by
    rw [← terminal_recover,← terminal_recover,he,ht]
  exact boundary_inj hk (funext fun i => Prod.ext (congrFun hb i) (congrFun hu i))

theorem four_to_one (hk : 0 < K) (f : Row K m → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ z : EdgeVec m, f (clean (boundaryHist K z))) ≤ 4*∑ y, f y := by
  let e : EdgeVec m ↪ Row K m × Boundary := ⟨_,anchored hk⟩
  calc
    _ = ∑ r ∈ univ.map e, f r.1 := by rw [sum_map]; rfl
    _ ≤ ∑ r : Row K m × Boundary, f r.1 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [mul_sum]

def margin (P : Law K m p) (r : Counts) :=
  mon r P.a P.b P.c P.b + mon r P.c P.b P.a P.b -
  (mon r P.b P.c P.b P.a + mon r P.b P.a P.b P.c)

theorem margin_exact (P : Law K m p) (z : EdgeVec m) (hn : ¬ ∃ a, ∀ i, z i = a) :
    let x := boundaryHist K z
    P.tab (clean x) (label x) - P.tab (clean x) (!label x) = margin P (hist z) := by
  dsimp only
  rw [P.edge_same z hn,P.edge_flip z (fun ⟨a,h⟩ => hn ⟨(a,a),h⟩)]
  have h (g : Boundary → Boundary) : P.edgeWeight (g ∘ z) = mon (hist z)
      (edgePair P.a P.b P.c (g (false,false))) (edgePair P.a P.b P.c (g (true,false)))
      (edgePair P.a P.b P.c (g (true,true))) (edgePair P.a P.b P.c (g (false,true))) :=
    mon_prod z (fun x => edgePair P.a P.b P.c (g x))
  rw [h jointFlip,h (toggle false),h (toggle true)]
  have h0 : P.edgeWeight z = mon (hist z) P.a P.b P.c P.b :=
    mon_prod z (edgePair P.a P.b P.c)
  rw [h0]
  rfl

def witness (P Q : Law K m p) (r : Counts) :=
  if 0 < r.1 ∧ 0 < r.2.1 then
    max 0 (min (margin P r/bayesRisk P.tab) (-margin Q r/bayesRisk Q.tab))
  else 0

theorem nonconstant {z : EdgeVec m} (h : 0 < (hist z).1 ∧ 0 < (hist z).2.1) :
    ¬ ∃ a, ∀ i, z i = a := by
  rintro ⟨⟨_|_,_|_⟩,he⟩ <;> simp [hist,count,he] at h

theorem record_cost (P : Law K m p) (δ : Rule K m) (y : Row K m) (b : Bool) :
    (P.tab y b - P.tab y (!b))*δ.prob y (!b) ≤ recordExcessRisk P.tab δ y := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (le_maxClassMass P.tab y b) (le_refl (P.tab y (!b)))) (δ.nonneg y (!b))) ?_
  exact single_le_sum (f := fun l => (maxClassMass P.tab y - P.tab y l)*δ.prob y l)
    (fun l _ => mul_nonneg (sub_nonneg.mpr (le_maxClassMass _ _ _)) (δ.nonneg y l))
    (mem_univ _)

theorem lower_sum (P Q : Law K m p) (hp : 0 < bayesRisk P.tab) (hq : 0 < bayesRisk Q.tab) :
    quadSum (2*m+1) (witness P Q) ≤ 8*minimax P.tab Q.tab := by
  obtain ⟨δ,hδ⟩ := minimax_attained P.tab Q.tab
  let f (y : Row K m) := recordExcessRisk P.tab δ y / bayesRisk P.tab +
    recordExcessRisk Q.tab δ y / bayesRisk Q.tab
  have hf : ∀ y, 0 ≤ f y := fun y => add_nonneg
    (div_nonneg (recordExcessRisk_nonneg _ _ y) hp.le)
    (div_nonneg (recordExcessRisk_nonneg _ _ y) hq.le)
  rw [← count_expansion]
  refine le_trans ?_ ((four_to_one P.posK f hf).trans ?_)
  · refine sum_le_sum fun z _ => ?_
    let x := boundaryHist K z
    let y := clean x
    let b := label x
    rw [witness]
    split
    · rename_i h
      apply max_le (hf _)
      have hn := nonconstant h
      rw [← margin_exact P z hn,← margin_exact Q z hn]
      have ht : δ.prob y b + δ.prob y (!b) = 1 := by
        have hh := δ.sum_one y
        rw [Fintype.sum_bool] at hh
        cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith
      let u := (P.tab y b - P.tab y (!b))/bayesRisk P.tab
      let v := -(Q.tab y b - Q.tab y (!b))/bayesRisk Q.tab
      calc
        min u v = min u v * δ.prob y (!b) + min u v * δ.prob y b := by
          rw [← mul_add,add_comm _ (δ.prob y b),ht,mul_one]
        _ ≤ u * δ.prob y (!b) + v * δ.prob y b :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (δ.nonneg _ _))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (δ.nonneg _ _))
        _ ≤ f y := by
          have hq' := record_cost Q δ y (!b)
          rw [Bool.not_not] at hq'
          unfold u v f
          rw [div_mul_eq_mul_div,div_mul_eq_mul_div,neg_sub]
          exact add_le_add (div_le_div_of_nonneg_right (record_cost P δ y b) hp.le)
            (div_le_div_of_nonneg_right hq' hq.le)
    · exact hf _
  · rw [← hδ,relative,excessRisk_eq_sum,excessRisk_eq_sum]
    unfold f
    rw [sum_add_distrib,← sum_div,← sum_div]
    generalize (∑ y, recordExcessRisk P.tab δ y) / bayesRisk P.tab = a
    generalize (∑ y, recordExcessRisk Q.tab δ y) / bayesRisk Q.tab = b
    linarith [le_max_left a b,le_max_right a b]

end
end RenewalQEC.Distance.Interval
