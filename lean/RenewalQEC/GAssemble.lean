import RenewalQEC.GSeparate

/-! # G.5. Factorization of the square law into two independent experiments -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def layout (m : ℕ) : Back m × Sites m × Noise m ≃ Trial m :=
  ((Equiv.prodComm _ _).trans (Equiv.prodProdProdComm _ _ _ _)).trans
    (Equiv.prodCongr (fill mid mid_inj) (fill touch touch_inj))

theorem split_raw (p v q r : ℝ) (z : Sites m) (e : Noise m) (b : Back m) :
    raw p v q r (assemble z e b) = ambient p q r b * column v q r z e := by
  unfold raw ambient column assemble
  rw [← (extend mid mid_inj).prod_comp,Fintype.prod_sum_type,
    ← (extend touch touch_inj).prod_comp,Fintype.prod_sum_type]
  have hl (i : Axis m) : localLaw p v r (mid i) = measured 0.03 v r :=
    if_pos rfl
  have hr (i : Outer m) : localLaw p v r i.val = measured p 0.03 r :=
    if_neg (off_mid i)
  have ho {A I : Type} (f : A → I) (hf : Function.Injective f) (u : Outside f) :
      extend f hf (.inr u) = u.val := rfl
  simp only [left,ho,fill_in,fill_out,hl,hr]
  ring

theorem split_law (p v q r : ℝ) (g : Trial m → ℝ) :
    ∑ s, raw p v q r s*g s = ∑ b, ambient p q r b *
      ∑ z, ∑ e, column v q r z e*g (assemble z e b) := by
  rw [← (layout m).sum_comp (fun s => raw p v q r s*g s),Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  change raw p v q r (assemble z e b)*g (assemble z e b) = _
  rw [split_raw,mul_assoc]

theorem ambient_nn (h : Params p v q r) (b : Back m) : 0 ≤ ambient p q r b := by
  refine mul_nonneg (prod_nonneg fun _ _ => measured_nonneg h.bulk h.late _) (prod_nonneg ?_)
  intro i _
  unfold bern
  split
  · exact h.early.1
  exact sub_nonneg.mpr h.early.2

theorem ambient_one (p q r : ℝ) (m : ℕ) : ∑ b : Back m, ambient p q r b = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [ambient,← mul_sum,← sum_mul]
  rw [← Fintype.prod_sum (fun _ : Outer m => measured p 0.03 r),
    ← Fintype.prod_sum (fun _ : Other m => bern q)]
  simp [measured_one,bern]

end
end RenewalQEC.Distance.Surface.Square.Column
