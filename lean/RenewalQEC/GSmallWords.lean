import RenewalQEC.GLocalGap

/-! # G.2. A product bound for the two remaining translates -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}


def small (d : ℕ) := exp (-((d:ℝ)*(gapSize/2)))

theorem log_weight (P : Law K m p) (z : Words d) :
    log (wt P.atoms z) = total (fun i => log (P.atoms i)) z :=
  log_prod fun i _ => (atom_pos P (z i)).ne'

theorem log_ratio (P : Law K m p) (t : Bool) (z : Words d) :
    total (P.contrast t) z = log (wt P.atoms z / wt P.atoms (toggle t ∘ z)) := by
  rw [log_div (wt_pos (atom_pos P) _).ne' (wt_pos (atom_pos P) _).ne',
    log_weight,log_weight]
  simp only [total,Law.contrast,Law.alt,Function.comp_apply,sum_sub_distrib]

theorem product_gap (P : Law K m p) (t u : Bool) (z : Words d)
    (h : (d:ℝ)*(gapSize/2) ≤ total (score P t u) z) :
    wt P.atoms (remaining t u ∘ z) ≤ wt P.atoms z*small d := by
  have hh : total (score P t u) z = log (wt P.atoms z)-log (wt P.atoms (remaining t u ∘ z)) := by
    rw [log_weight,log_weight]
    simp only [score,total,Function.comp_apply,
      log_div (atom_pos P _).ne' (atom_pos P _).ne',sum_sub_distrib]
  rw [hh] at h
  rw [← div_le_iff₀' (wt_pos (atom_pos P) z),small,
    ← log_le_log_iff (div_pos (wt_pos (atom_pos P) _) (wt_pos (atom_pos P) _)) (exp_pos _),
    log_div (wt_pos (atom_pos P) _).ne' (wt_pos (atom_pos P) _).ne',log_exp]
  linarith

theorem both_products (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t u : Bool)
    (z : Words d) (hd : fluct (P.sym t) z ≤ (d:ℝ)*(e*gapSize/4))
    (hs : 2*(p/e)*|x| ≤ gapSize/4) :
    wt P.atoms (remaining t u ∘ z) ≤ wt P.atoms z*small d ∧
    wt Q.atoms (remaining t u ∘ z) ≤ wt Q.atoms z*small d := by
  have hh := local_gap h k hn t u z hd hs
  exact ⟨product_gap P t u z hh.1,product_gap Q t u z hh.2⟩

theorem small_eventually : ∀ᶠ d : ℕ in Filter.atTop, small d ≤ 1/2 := by
  filter_upwards [Filter.eventually_ge_atTop 24] with d hd
  have hu : (24:ℝ) ≤ d := by exact_mod_cast hd
  have hp := log_pos (by norm_num : (1:ℝ) < 4)
  rw [small,exp_neg,inv_eq_one_div,one_div_le_one_div (exp_pos _) (by norm_num)]
  refine le_trans (by norm_num : (2:ℝ) ≤ 4) ?_
  rw [← log_le_iff_le_exp (by norm_num)]
  unfold gapSize
  nlinarith

end
end RenewalQEC.Distance.SuppG.Margin
