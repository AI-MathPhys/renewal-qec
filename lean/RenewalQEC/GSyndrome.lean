import RenewalQEC.GTranslate

/-! # G.3. From the eight shifts to a full-width syndrome affinity bound -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval
variable {m : ℕ} {v w : ℝ}

theorem compatible {x y : Pattern 2 m} (he : clean x = clean y) :
    ∃ a : Site 2, y = shift a ∘ x := by
  obtain ⟨u,hu⟩ := shift_prefix he
  refine ⟨(u,label y ^^ label x),?_⟩
  funext i
  refine Prod.ext (hu i) ?_
  change (fun j => (y j).2) i = ((label y ^^ label x) ^^ (fun j => (x j).2) i)
  rw [← terminal_recover y,← terminal_recover x,he]
  cases i using Fin.cases <;> simp [terminalEquiv]

theorem coarse {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq Y]
    (f : X → Y) (T : I → X → X) (h : ∀ x y, f x = f y → ∃ i, y = T i x)
    (a b : X → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    siteAffinity (fun j => ∑ i, if f i = j then a i else 0)
      (fun j => ∑ i, if f i = j then b i else 0) ≤ ∑ i, siteAffinity a (b ∘ T i) := by
  classical
  let F := fun j x y => √((if f x = j then a x else 0)*(if f y = j then b y else 0))
  have hl (j : Y) : √((∑ x, if f x = j then a x else 0)*(∑ y, if f y = j then b y else 0))
      ≤ ∑ x, ∑ y, F j x y :=
    Surface.split_root (fun i => ite_nonneg (ha i) le_rfl) (fun i => ite_nonneg (hb i) le_rfl)
  refine (sum_le_sum (s := univ) fun j _ => hl j).trans ?_
  simp only [siteAffinity]
  rw [sum_comm,sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun x _ => ?_
  have hj (j : Y) (hne : j ≠ f x) : ∑ y, F j x y = 0 := by simp [F,Ne.symm hne]
  rw [Fintype.sum_eq_single (f x) hj]
  let B := fun i => √(a x*b (T i x))
  calc
    _ ≤ ∑ y, ∑ i, if y = T i x then B i else 0 := by
      refine sum_le_sum fun y _ => ?_
      have hn (i) (_ : i ∈ univ) : 0 ≤ if y = T i x then B i else 0 :=
        ite_nonneg (sqrt_nonneg _) le_rfl
      by_cases he : f x = f y
      · obtain ⟨i,hi⟩ := h x y he
        refine le_trans ?_ (single_le_sum hn (mem_univ i))
        simp only [F,if_pos he.symm,if_pos hi,if_true,B]
        rw [hi]
      · simp only [F,if_true,if_neg (Ne.symm he),mul_zero,sqrt_zero]
        exact sum_nonneg hn
    _ = _ := by rw [sum_comm]; simp [B]

theorem syndrome_cap (hv : v ∈ J) (hw : w ∈ J) (m : ℕ) :
    siteAffinity (recordLaw 2 m 0.03 v) (recordLaw 2 m 0.03 w) ≤
      8*rho v w^(2*m+1) := by
  let T := fun (i : Site 2) (x : Pattern 2 m) => shift i ∘ x
  let A := fun x : Pattern 2 m => iidMass (law v) x
  let B := fun x : Pattern 2 m => iidMass (law w) x
  have ha (x) : 0 ≤ A x := prod_nonneg fun _ _ => nn hv _
  have hb (x) : 0 ≤ B x := prod_nonneg fun _ _ => nn hw _
  refine (coarse clean T (fun _ _ he => compatible he) A B ha hb).trans ?_
  have hu (i : Site 2) : siteAffinity A (B ∘ T i) ≤ rho v w^(2*m+1) := by
    have hi := Interval.product_affinity (nn hv) (show ∀ j, 0 ≤ (law w ∘ shift i) j from
      fun j => nn hw _) (2*m+1)
    exact hi.le.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => sqrt_nonneg _)
      (all_shifts hv hw i) _)
  refine (sum_le_sum (s := univ) fun i _ => hu i).trans_eq ?_
  simp [Site,Mask]

theorem calibration_cap (hv : v ∈ J) (hw : w ∈ J) (m : ℕ) :
    siteAffinity (samples (recordLaw 2 m 0.03) 2 v) (samples (recordLaw 2 m 0.03) 2 w) ≤
      64*(rho v w^2)^(2*m+1) := by
  have h : Sampling (recordLaw 2 m 0.03) J :=
    ((model.source_sampling interiorJ).samples_ok _).map _
  refine (Interval.product_affinity (h v hv).1 (h w hw).1 2).le.trans ?_
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => sqrt_nonneg _) (syndrome_cap hv hw m) 2).trans_eq ?_
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (2*m+1)]
  norm_num

end
end RenewalQEC.Distance.TwoRecords
