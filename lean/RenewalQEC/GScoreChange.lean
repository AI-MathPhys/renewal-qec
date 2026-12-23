import RenewalQEC.GMeanGap

/-! # G.2. Log-score control under a change of parameter -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}


theorem log_bound (he : 0 < e) (hx : e ≤ x) (hy : e ≤ y) :
    |log x-log y| ≤ |x-y|/e := by
  have aux {a b : ℝ} (ha : e ≤ a) (hb : e ≤ b) : log a-log b ≤ |a-b|/e := by
    have h1 := he.trans_le ha
    have h2 := he.trans_le hb
    rw [← log_div h1.ne' h2.ne']
    refine (log_le_sub_one_of_pos (div_pos h1 h2)).trans ?_
    rw [div_sub_one h2.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) h2.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) he hb)
  exact abs_sub_le_iff.mpr ⟨aux hx hy,by rw [abs_sub_comm x];exact aux hy hx⟩

def Nearby (P Q : Law K m p) (δ : ℝ) :=
  P.a = Q.a+p*δ ∧ P.b = Q.b-p*δ ∧ P.c = Q.c+p*δ ∧ |δ| ≤ 1

theorem physical (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    Nearby (G.law hd hv) (G.law hd hw) (v-w) := by
  refine ⟨?_,?_,?_,abs_le.mpr ⟨by linarith [hv.1,hw.2],by linarith [hw.1,hv.2]⟩⟩ <;>
    simp only [Model.law,finiteLaw,quietMass] <;> ring

theorem log_atom (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (i : Boundary) :
    |log (P.atoms i)-log (Q.atoms i)| ≤ p/e*|x| := by
  refine (log_bound h.eps (h.low i) (k.low i)).trans_eq ?_
  rcases i with ⟨_|_,_|_⟩ <;>
    simp [Law.atoms,edgePair,hn.1,hn.2.1,hn.2.2.1,abs_mul,abs_of_pos P.hp] <;> ring

theorem log_score (h : Box e P) (k : Box e Q) (hn : Nearby P Q x) (t : Bool) (i : Boundary) :
    |P.contrast t i-Q.contrast t i| ≤ 2*(p/e)*|x| := by
  have hs := abs_sub (log (P.atoms i)-log (Q.atoms i))
    (log (P.atoms (toggle t i))-log (Q.atoms (toggle t i)))
  simp only [Law.contrast,Law.alt,Function.comp_apply]
  rw [sub_sub_sub_comm]
  exact hs.trans ((add_le_add (log_atom h k hn i) (log_atom h k hn (toggle t i))).trans_eq (by ring))

theorem log_tilt (P Q : Law K m p) (t : Bool) (i : Boundary) :
    log (P.tilted Q t i) = log (P.atoms i)-Q.contrast t i/2 := by
  rw [Law.tilted,log_mul (P.entry_pos i).ne' (Q.root_pos _ _).ne',Law.oddsRoot,
    Law.twice,log_div (sqrt_pos.mpr (Q.entry_pos _)).ne' (sqrt_pos.mpr (Q.entry_pos _)).ne',
    log_sqrt (Q.entry_pos _).le,log_sqrt (Q.entry_pos _).le]
  simp only [Law.contrast,Law.alt,Law.atoms,Function.comp_apply]
  ring

theorem self_weight (P : Law K m p) (t : Bool) (i : Boundary) :
    P.tilted P t i = P.sym t i*P.aff := by
  rw [Law.sym,div_mul_cancel₀ _ P.aff_pos.ne',Law.alt,Function.comp_apply,
    Law.tilted,Law.oddsRoot,Law.twice,Law.atoms,sqrt_mul (P.entry_pos _).le]
  have he := sqrt_pos.mpr (P.entry_pos i)
  field_simp
  rw [sq_sqrt (P.entry_pos i).le,mul_comm]

end
end RenewalQEC.Distance.SuppG.Margin
