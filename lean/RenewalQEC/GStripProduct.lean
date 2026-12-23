import RenewalQEC.GFaceMean

/-! # G.5. Exact product distribution on the observed terminal checks -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

theorem face_atom (s : Region m) (p v r : ℝ) (b : Fin (size s) → Bool) :
    (∑ x : History m, (∏ u, law s p v r u (x u)) *
      if (fun i => parity (fun c => x (point s (i,c)))) = b then 1 else 0) =
      trials (size s) (mean p r v) b := by
  let A := Fin (size s) × Face
  let g (x : History m) : ℝ :=
    if (fun i => parity (fun c => x (point s (i,c)))) = b then 1 else 0
  have hl (a : A) : law s p v r (point s a) = measured p v r := by
    rw [law,if_neg (in_strip s a).2,if_pos (in_strip s a).1]
  have ht : ∑ y : Outside (point s) → Site 2,
      ∏ i : Outside (point s), law s p v r i.val (y i) = 1 := by
    rw [← Fintype.prod_sum (fun i : Outside (point s) => law s p v r i.val)]
    simp [law_one]
  have hg (x : A → Site 2) (y : Outside (point s) → Site 2) :
      g (fill (point s) (distinct s) (x,y)) =
      if (fun i => parity (fun c => x (i,c))) = b then 1 else 0 := by
    simp only [g,fill_in]
  rw [separate (point s) (distinct s) (law s p v r) g]
  simp only [hl,hg,← sum_mul,← mul_sum,ht,mul_one]
  let f (i : Fin (size s)) (x : Face → Site 2) :=
    if parity x = b i then ∏ c, measured p v r (x c) else 0
  have hf (i) : bern (mean p r v) (b i) = ∑ a, f i a := (face_mean p v r (b i)).symm
  unfold trials
  simp_rw [hf]
  rw [Fintype.prod_sum f,← (Equiv.curry (Fin (size s)) Face (Site 2)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_prod_type]
  change _ = ∏ i, f i (fun c => x (i,c))
  unfold f
  simp only [Fintype.prod_ite_zero,funext_iff]
  split <;> simp

theorem push_obs (s : Region m) (p v q r : ℝ) :
    push (table s p v q r) (obs s) = trials (size s) (mean p r v) := by
  funext b
  rw [table,joint_push,Fintype.sum_prod_type,← face_atom]
  refine sum_congr rfl fun x _ => ?_
  have he (e : Early m → Bool) : obs s (observedBits (x,e)) =
      fun i => parity (fun c => x (point s (i,c))) := funext (face_value s (x,e))
  simp only [he,weightAt,← ite_sum_zero,← mul_sum,noise_one,mul_one]
  split <;> simp

end
end RenewalQEC.Distance.Surface.Square.Strip
