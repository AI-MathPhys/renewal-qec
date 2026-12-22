import RenewalQEC.GSiteSupport

/-! # G.5. Product experiment and exact pushforward for the odd patch -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {m : ℕ} {p q r v w : ℝ}

def localLaw (p v r : ℝ) (u : Pos m) : Site 2 → ℝ :=
  if u.2 = center m then measured 0.03 v r else measured p 0.03 r

def raw (p v q r : ℝ) (s : Trial m) :=
  (∏ u : Pos m, localLaw p v r u (s.1 u)) * ∏ i : Early m, bern q (s.2 i)

def mass (p v q r : ℝ) (o : Out m) :=
  ∑ s : Trial m, if outcome s = o then raw p v q r s else 0

structure Params (p v q r : ℝ) : Prop where
  bulk : valid p 0.03
  recur : v ∈ Set.Ioo (0:ℝ) 1
  early : q ∈ Set.Icc (0:ℝ) 1
  late : r ∈ Set.Ioo (0:ℝ) 1

theorem local_nonneg (h : Params p v q r) (u : Pos m) (z : Site 2) :
    0 ≤ localLaw p v r u z := by
  unfold localLaw
  split
  · exact measured_nonneg (valid_center h.recur) h.late _
  · exact measured_nonneg h.bulk h.late _

theorem flips_nonneg (hq : q ∈ Set.Icc (0:ℝ) 1) (e : Early m → Bool) :
    0 ≤ ∏ i, bern q (e i) := by
  refine prod_nonneg fun i _ => ?_
  unfold bern; split
  · exact hq.1
  · exact sub_nonneg.mpr hq.2

theorem raw_nonneg (h : Params p v q r) (s : Trial m) : 0 ≤ raw p v q r s :=
  mul_nonneg (prod_nonneg fun _ _ => local_nonneg h _ _) (flips_nonneg h.early _)

theorem raw_one (m : ℕ) (p v q r : ℝ) : ∑ s : Trial m, raw p v q r s = 1 := by
  have h1 : (∑ x : History m, ∏ u : Pos m, localLaw p v r u (x u)) = 1 := by
    rw [← Fintype.prod_sum (@localLaw m p v r)]
    refine prod_eq_one fun u _ => ?_
    unfold localLaw
    split <;> apply measured_one
  have h2 : (∑ e : Early m → Bool, ∏ i, bern q (e i)) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Early m => bern q)]
    refine prod_eq_one fun i _ => ?_
    simp [bern]
  rw [Fintype.sum_prod_type]
  simp only [raw,← mul_sum,h2,mul_one,h1]

theorem mass_nonneg (h : Params p v q r) (o : Out m) : 0 ≤ mass p v q r o :=
  sum_nonneg fun _ _ => ite_nonneg (raw_nonneg h _) le_rfl

theorem mass_one (m : ℕ) (p v q r : ℝ) : ∑ o : Out m, mass p v q r o = 1 := by
  unfold mass
  rw [sum_comm]
  simp [raw_one]

theorem opposite_twice : Function.Involutive (@opposite m) := by
  intro o; simp [opposite]

theorem opposite_one (m : ℕ) (p v q r : ℝ) :
    ∑ o : Out m, mass p v q r (opposite o) = 1 :=
  (Equiv.sum_comp opposite_twice.toPerm (mass p v q r)).trans (mass_one m p v q r)

end
end RenewalQEC.Distance.Surface.Square
