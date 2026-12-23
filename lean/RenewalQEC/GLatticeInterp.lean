import RenewalQEC.GLatticeAxis

/-! # G.4–G.5. Endpoint-preserving interpolation in either coordinate system -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

theorem level_mem (hn : 0 < n) (i : Fin (n+1)) : level i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold level; positivity,((level_strict hn).monotone (Fin.le_last _)).trans
    (level_top hn).le⟩

theorem coord_mono (b : Bool) : Monotone (coord b) := by
  cases b
  · exact monotone_id
  exact fun _ _ h => sqrt_le_sqrt h

def pin (n : ℕ) (b : Bool) (i : Fin (n+1))
    (hl : level i = 0 → i = 0) (hu : level i = 1 → i = Fin.last n) :
    AxisData n b (level i) where
  idx _ := i
  prob j := if j then 0 else 1
  nn j := by cases j <;> norm_num
  one := by simp
  mean := by simp
  zero h _ := hl h
  top h _ := hu h

def interiorAxis (hn : 0 < n) (b : Bool) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (i : Fin n) (hl : level i.castSucc ≤ x) (hr : x ≤ level i.succ) :
    AxisData n b x := by
  let a := coord b (level i.castSucc)
  let c := coord b (level i.succ)
  have he : a < c := coord_strict b (level_mem hn _).1
    (level_strict hn (show i.castSucc < i.succ from Nat.lt_succ_self _))
  have h := interpolate (show (0:ℝ) < 1 by norm_num) (coord_mono b hl) (coord_mono b hr) he
  refine ⟨fun j => if j then i.succ else i.castSucc,_,h.nn,h.unit,?_,
    fun e => (hx.1.ne' e).elim,fun e => (hx.2.ne e).elim⟩
  refine Eq.trans ?_ h.mean
  apply sum_congr rfl
  rintro (_|_) _ <;> rfl

def axis (hn : 0 < n) (b : Bool) (hx : x ∈ Set.Icc (0:ℝ) 1) : AxisData n b x := by
  by_cases h0 : x = 0
  · subst x
    exact (level_zero n) ▸ pin n b 0 (fun _ => rfl) (by simp [level_zero])
  by_cases h1 : x = 1
  · subst x
    exact (level_top hn) ▸ pin n b (Fin.last n) (by simp [level_top hn]) (fun _ => rfl)
  have hi := adjacent hn hx
  exact interiorAxis hn b ⟨lt_of_le_of_ne hx.1 (Ne.symm h0),lt_of_le_of_ne hx.2 h1⟩
    (Classical.choose hi) (Classical.choose_spec hi).1 (Classical.choose_spec hi).2

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
