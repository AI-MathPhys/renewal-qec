import RenewalQEC.GNoiseSites
import RenewalQEC.GPhysicalP7

/-! # G.5. The derivative bound for physical measured likelihoods -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset SuppG
variable {m : ℕ} {p v w q r t : ℝ}

def meanD (m : ℕ) (p v w q r t : ℝ) :=
  ∑ z : Out m × Pair m, tiltMass m p v w q r t z * (disagreements (coupled z.2):ℝ)

theorem mean_eq (m : ℕ) (p v w q r t : ℝ) :
    meanD m p v w q r t =
      (∑ o : Out m, weight t (mass p v q r o) (mass p w q r (opposite o)) *
        (∑ s : Pair m, kernel p v w q r o s * (disagreements (coupled s):ℝ))) /
          H m p v w q r t := by
  rw [meanD,Fintype.sum_prod_type]
  simp only [tiltMass,joint,div_mul_eq_mul_div,← sum_div,mul_assoc,← mul_sum]
  rfl

theorem physical_slope (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : 0 < q) (hu : 0 < 1-2*q) (ht : t ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    |deriv (fun a => log (H m p v w a r t)) q|/(side m:ℝ) ≤
      4*meanD m p v w q r t/((side m:ℝ)*q*(1-q)) := by
  have hq' : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hq,by linarith⟩
  let P (a : ℝ) (o : Out m) := mass p v a r o
  let Q (a : ℝ) (o : Out m) := mass p w a r (opposite o)
  let K := @kernel m p v w q r
  let A (_ : Out m) (s : Pair m) := (coupled s).1.2
  let B (o : Out m) (s : Pair m) := if K o s = 0 then A o s else (coupled s).2.2
  let D (_ : Out m) (s : Pair m) := (disagreements (coupled s):ℝ)
  have hp (o : Out m) : 0 < P q o := attainable h hq' o
  have hh (o : Out m) : 0 < Q q o := attainable {h with recur := hw} hq' (opposite o)
  have hQ (o : Out m) : HasDerivAt (fun a => Q a o) (slope flipOut (Q q) q o) q :=
    mass_slope p w r hu (opposite o)
  rw [mean_eq]
  refine derivative_bound flipOut P Q hp hh (mass_slope p v r hu) hQ ht hq hu K D
    (kernel_nonneg h hw) A B ?_ ?_ ?_ (by unfold side; positivity)
  · intro o i
    rw [div_eq_iff (hp o).ne',mul_comm]
    exact (swap_ratio hq' p v r o i).trans
      (posterior_left h hw o (fun s => bitRatio q (s.2 i))).symm
  · intro o i
    rw [div_eq_iff (hh o).ne',mul_comm]
    refine (swap_ratio hq' p w r (opposite o) i).trans
      ((posterior_right h hw o (fun s => bitRatio q (s.2 i))).symm.trans ?_)
    refine congrArg (fun x => Q q o * x) (sum_congr rfl fun s _ => ?_)
    by_cases he : K o s = 0
    · change K o s * _ = _
      rw [he,zero_mul,zero_mul]
    · simp only [B,if_neg he,K]
  · intro o s
    by_cases he : K o s = 0
    · simp only [B,if_pos he,changes,ite_true,sum_const_zero]
      unfold D; positivity
    rw [show B o s = (coupled s).2.2 from if_neg he]
    obtain ⟨hl,hr⟩ := kernel_supported he
    exact four_bits hl hr

end
end RenewalQEC.Distance.Surface.Square
