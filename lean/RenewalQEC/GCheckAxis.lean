import RenewalQEC.GCheckFraction

/-! # G.4–G.5. Quantitative checks of a marginal of the exact grid transition -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}
open Lattice
open scoped Classical
variable {V W R Q n : ℕ} {v w q r : ℝ} {b : Bool}

open Arithmetic

def cellRatio (pow : Bool) (n k : ℕ) (x : ℝ) :=
  if pow then (√(x*n^4)-(k:ℝ)^2)/(((k:ℝ)+1)^2-(k:ℝ)^2)
  else (x*n^4-(k:ℝ)^4)/(((k:ℝ)+1)^4-(k:ℝ)^4)

theorem ratio_bounds {k : ℕ} {p : Bool} (hb : 0 < B)
    (h : fracOK p n A B k S l u = true) :
    Bounds S l u (cellRatio p n k (A/B)) := by
  cases p
  · simpa only [cellRatio,Bool.false_eq_true,if_false,div_mul_eq_mul_div] using ordinary_frac hb h
  simpa only [cellRatio,if_true,div_mul_eq_mul_div] using root_frac hb h

theorem frac_scale (p : Bool) (hn : 0 < n) (i : Fin n) (ht : 0 ≤ t) :
    (coord p t - coord p (level i.castSucc)) /
      (coord p (level i.succ)-coord p (level i.castSucc)) = cellRatio p n i.val t := by
  have hd : 0 < (n:ℝ) := by positivity
  cases p
  · simp only [coord,cellRatio,level,Bool.false_eq_true,if_false,Fin.val_castSucc,Fin.val_succ,
      Nat.cast_succ]
    field_simp
  have he (x : ℝ) : √(x^4) = x^2 := by rw [show x^4 = (x^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  simp only [coord,cellRatio,level,if_true,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ,
    sqrt_div (by positivity : (0:ℝ) ≤ (↑i.val+1)^4),sqrt_div (by positivity : (0:ℝ) ≤ (i.val:ℝ)^4),
    sqrt_mul ht,he]
  field_simp

theorem unique_cell (hn : 0 < n) {i j : Fin n} (hl : level i.castSucc < t)
    (hu : t < level i.succ) (hx : level j.castSucc ≤ t) (hy : t ≤ level j.succ) : i = j := by
  have h1 := (level_strict hn).lt_iff_lt.mp (hl.trans_le hy)
  have h2 := (level_strict hn).lt_iff_lt.mp (hx.trans_lt hu)
  change i.val < j.val+1 at h1
  change j.val < i.val+1 at h2
  omega

def indexMean {x : ℝ} (P : AxisData n b x) :=
  ∑ j, P.prob j * ((P.idx j).val:ℝ)

theorem axis_mean (hn : 0 < n) (p : Bool) (hx : t ∈ Set.Icc (0:ℝ) 1)
    (i : Fin n) (hl : level i.castSucc < t) (hu : t < level i.succ) :
    indexMean (Lattice.axis hn p hx) = i.val + cellRatio p n i.val t := by
  have hl' : t ≠ 0 := ((level_mem hn _).1.trans_lt hl).ne'
  have hu' : t ≠ 1 := (hu.trans_le (level_mem hn _).2).ne
  have he := adjacent hn hx
  have hi := unique_cell hn hl hu (Classical.choose_spec he).1 (Classical.choose_spec he).2
  have hd := coord_strict p (level_mem hn i.castSucc).1
    (level_strict hn (show i.castSucc < i.succ from Nat.lt_succ_self _))
  have hp := sub_pos.mpr hd
  rw [← frac_scale p hn i hx.1]
  simp only [Lattice.axis,dif_neg hl',dif_neg hu',indexMean,interiorAxis,Fintype.sum_bool,
    fraction,if_true,Bool.false_eq_true,if_false,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ,one_mul]
  rw [← hi,show coord p t - coord p (level i.castSucc)+(coord p (level i.succ)-coord p t) =
    coord p (level i.succ) - coord p (level i.castSucc) by ring]
  field_simp
  ring

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
