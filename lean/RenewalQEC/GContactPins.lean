import RenewalQEC.GContactTotal
import RenewalQEC.GSpokeMask

/-! # G.5. Conditioning on an arbitrary set of exterior terminal assignments -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev Pins (m : ℕ) := Outer m → Option Bool
abbrev ParPins (m : ℕ) := Axis m → Option Bool
def keep (j : Option Bool) (b : Bool) : ℝ := if j = some (!b) then 0 else 1
def priorProb (t : ℝ) (j : Option Bool) := j.elim 1 (bern t)
def fixedSite (p r : ℝ) (j : Option Bool) (z : Site 2) :=
  measured p 0.03 r z*keep j z.2 / priorProb (terminalRate p 0.03 r) j

theorem keep_nn (j : Option Bool) (b : Bool) : 0 ≤ keep j b := ite_nonneg le_rfl zero_le_one

theorem keep_bit (r : ℝ) (j : Option Bool) : ∑ b, bern r b*keep j b = priorProb r j := by
  rcases j with _|⟨_|_⟩ <;> simp [keep,priorProb,bern]

theorem keep_site (p r : ℝ) (j : Option Bool) :
    ∑ z : Site 2, measured p 0.03 r z*keep j z.2 = priorProb (terminalRate p 0.03 r) j := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [← sum_mul,terminal_law,keep_bit]

theorem prior_pos (hr : r ∈ Set.Ioo (0:ℝ) 1) (j : Option Bool) :
    0 < priorProb r j := by
  rcases j with _|⟨_|_⟩ <;> simp [priorProb,bern] <;> linarith [hr.1,hr.2]

theorem terminal_interior (h : Params p v q r) : terminalRate p 0.03 r ∈ Set.Ioo (0:ℝ) 1 := by
  have hn (b : Bool) : 0 < bern (terminalRate p 0.03 r) b := by
    rw [← terminal_law]
    refine sum_pos' (fun _ _ => measured_nonneg h.bulk h.late _)
      ⟨flat 2 false,mem_univ _,?_⟩
    exact (measured_support h.bulk h.late _).mpr (.inl (.inl rfl))
  exact ⟨hn true,sub_pos.mp (hn false)⟩

theorem fixedSite_prob (h : Params p v q r) (j : Option Bool) : Prob (fixedSite p r j) := by
  have hh := prior_pos (terminal_interior h) j
  refine ⟨fun z => div_nonneg (mul_nonneg (measured_nonneg h.bulk h.late _) (keep_nn _ _)) hh.le,?_⟩
  simp only [fixedSite,← sum_div,keep_site,div_self hh.ne']

theorem fixedSite_none (p r : ℝ) (z : Site 2) : fixedSite p r none z = measured p 0.03 r z := by
  simp [fixedSite,priorProb,keep]

def pairLaw (p r : ℝ) (a : Pins m) (i : Fin (2*m)) (s : Mask 2) :=
  ∑ z : Site 2 × Site 2, if z.1.1 + z.2.1 = s then
    fixedSite p r (a (spoke (i,false))) z.1 * fixedSite p r (a (spoke (i,true))) z.2 else 0

theorem pairLaw_prob (h : Params p v q r) (a : Pins m) (i : Fin (2*m)) :
    Prob (pairLaw p r a i) := by
  have ha := fixedSite_prob h (a (spoke (i,false)))
  have hb := fixedSite_prob h (a (spoke (i,true)))
  refine ⟨fun _ => sum_nonneg fun _ _ => ite_nonneg (mul_nonneg (ha.nn _) (hb.nn _)) le_rfl,?_⟩
  unfold pairLaw
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,hb.total,mul_one,ha.total]

theorem pairLaw_eq (p r : ℝ) (a : Pins m) (i : Fin (2*m))
    (ha : ∀ t, a (spoke (i,t)) = none) : pairLaw p r a i = pairMask p r := by
  funext s
  simp only [pairLaw,ha,fixedSite_none,pairMask]

end
end RenewalQEC.Distance.Surface.Square.Column
