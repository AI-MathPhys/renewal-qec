import RenewalQEC.GScorePerturb

/-! # G.2. A uniform neighborhood with a fixed mean log gap -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}

def gapSize : ℝ := log 4/6

theorem gap_pos : 0 < gapSize := div_pos (log_pos (by norm_num)) (by norm_num)

theorem gap_floor (h : Box e P) : gapSize ≤ meanGap P := by
  have ha := P.posA
  have hl : (1:ℝ)/6 ≤ (√P.a-√P.c)/(2*(√P.a+√P.c)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [h.sep]
  have hu : 4 ≤ P.a/P.c := (le_div_iff₀ P.hc).mpr (by linarith [h.room,P.hc',P.hp])
  exact (show gapSize = (1:ℝ)/6*log 4 by unfold gapSize; ring).le.trans
    (mul_le_mul hl (log_le_log (by norm_num) hu) (log_pos (by norm_num)).le
      ((by norm_num : (0:ℝ) ≤ 1/6).trans hl))

def score (P : Law K m p) (t u : Bool) (i : Boundary) :=
  log (P.atoms i/P.atoms (remaining t u i))

theorem atom_pos (P : Law K m p) (i : Boundary) : 0 < P.atoms i := P.entry_pos i

theorem score_size (h : Box e P) (t u : Bool) (i : Boundary) :
    |score P t u i| ≤ 1/e := by
  rw [score,log_div (atom_pos P i).ne' (atom_pos P _).ne']
  refine (log_bound h.eps (h.low i) (h.low _)).trans
    (div_le_div_of_nonneg_right ?_ h.eps.le)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (atom_pos P _).le).trans (h.high _),
    (sub_le_self _ (atom_pos P _).le).trans (h.high _)⟩

theorem score_shift (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t u : Bool) (i : Boundary) :
    |score P t u i-score Q t u i| ≤ 2*(p/e)*|x| := by
  rw [score,score,log_div (atom_pos P _).ne' (atom_pos P _).ne',
    log_div (atom_pos Q _).ne' (atom_pos Q _).ne',sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (log_atom h k hn _) (log_atom h k hn _)).trans_eq (by ring))

theorem local_gap (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t u : Bool)
    (z : Words d) (hd : fluct (P.sym t) z ≤ (d:ℝ)*(e*gapSize/4))
    (hs : 2*(p/e)*|x| ≤ gapSize/4) :
    (d:ℝ)*(gapSize/2) ≤ total (score P t u) z ∧ (d:ℝ)*(gapSize/2) ≤ total (score Q t u) z := by
  have he := h.eps
  have h1 := (abs_le.mp (dot_bound (P.sym t) z (score_size h t u))).1
  have hh : ∑ i, P.sym t i*score P t u i = meanGap P := mean_exact P t u
  rw [hh] at h1
  have h2 := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 1/e)
  rw [show (d:ℝ)*(e*gapSize/4)*(1/e) = d*(gapSize/4) by field_simp] at h2
  have h3 : total (score P t u) z-total (score Q t u) z ≤ d*(gapSize/4) := by
    rw [total,total,← sum_sub_distrib]
    refine (sum_le_sum fun i _ => ((le_abs_self _).trans
      (score_shift h k hn t u (z i))).trans hs).trans_eq ?_
    simp
  have hf := mul_le_mul_of_nonneg_left (gap_floor h) (Nat.cast_nonneg (α := ℝ) d)
  constructor <;> linarith only [h1,h2,h3,hf,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) gap_pos.le]

end
end RenewalQEC.Distance.SuppG.Margin
