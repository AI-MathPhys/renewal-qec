import RenewalQEC.GTestLimit

/-! # G.4. A finite lower bound for any number of identical line blocks -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

def radius (k : ℕ) (v w q r : ℝ) :=
  ∑ z : Word k, |Match.score (F v q r) (fun x => F w q r (flip x)) z|

theorem copies_lower (hv : Valid v q r) (hw : Valid w q r) (b c : ℝ)
    (k j : ℕ) (hk : 0 < k) :
    exp ((j:ℝ)*((k:ℝ)*rate v w q r b c-log (4*(1-q)^2))-
      √((j:ℝ)*(radius k v w q r)^2)) ≤
      copies k v w q r ((↑(k*j:ℕ):ℝ)*b) ((↑(k*j:ℕ):ℝ)*c) j := by
  let A := fun _ : Fin j => @F k v q r
  let D := fun _ : Fin j => fun z : Word k => F w q r (flip z)
  let R := radius k v w q r
  let B := (↑(k*j:ℕ):ℝ)*b
  let C := (↑(k*j:ℕ):ℝ)*c
  have he : Match.objective A D B C =
      normalized (fun u => (j:ℝ)*log (H k v w q r u)) B C := by
    funext u
    simp only [Match.objective,A,D,normalized,shared_H hv hw,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ho : ContinuousOn (Match.objective A D B C) rangeT := by
    rw [he]
    exact Square.normalized_cont (continuousOn_const.mul (H_cont hv hw k).continuousOn) B C
  obtain ⟨t,ht,hm⟩ := Square.minimum_exists ho
  have hl (i : Fin j) (z : Word k) (_ : 0 < A i z) :
      Match.score (A i) (D i) z ∈ Set.Icc (-R) R :=
    abs_le.mp (single_le_sum (fun x _ => abs_nonneg (Match.score (A i) (D i) x)) (mem_univ z))
  have hn (i : Fin j) : 0 < shared (A i) (D i) t := by
    rw [show shared (A i) (D i) t = H k v w q r t from shared_H hv hw _ _]
    exact H_pos hv hw _ _
  have hi : (∑ _ : Fin j, (R- -R)^2/4) ≤ (j:ℝ)*R^2 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine le_trans ?_ (Match.range_floor (a := A) (b := D)
    (fun _ _ => (F_pos hv _).le) (fun _ _ => (F_pos hw _).le)
    (fun _ _ => iff_of_true (F_pos hv _) (F_pos hw _)) hn ht hm hl hi)
  rw [he,exp_le_exp]
  refine sub_le_sub ?_ le_rfl
  obtain ⟨u,_,hu,hr⟩ := rate_at hv hw b c
  have hr' : rate v w q r b c ≤ normalized (slope v w q r) b c t := hr.le.trans (hu ht)
  have hp := (le_div_iff₀ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))).mp ((slope_limit hv hw ht).2 k hk).2
  simp only [normalized] at hr'
  simp only [normalized,B,C,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left hr' (mul_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg k))]

theorem bill_floor (hv : Valid v q r) (hw : Valid w q r) (b c : ℝ)
    (k j : ℕ) (hk : 0 < k) :
    (j:ℝ)*((k:ℝ)*rate v w q r b c-log (4*(1-q)^2)+log (4*q^2))-
      √((j:ℝ)*(radius k v w q r)^2) ≤ bill v w q r b c (k*j) := by
  have hp := hv.early.1
  have hx := (mul_le_mul_of_nonneg_left (copies_lower hv hw b c k j hk)
    (pow_nonneg (by positivity : 0 ≤ 4*q^2) j)).trans (repeat_test hv hw k j _ _)
  have hl := log_le_log (by positivity) hx
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at hl
  unfold bill
  linarith

end
end RenewalQEC.Distance.Surface.Line
