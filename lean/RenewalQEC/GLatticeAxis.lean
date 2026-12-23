import RenewalQEC.GGridSupport

/-! # G.4–G.5. An adjacent fourth-power cell for every normalized coordinate -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

def level (i : Fin (n+1)) := (i.val:ℝ)^4 / (n:ℝ)^4

theorem level_top (hn : 0 < n) : level (Fin.last n) = 1 := by
  simp [level,hn.ne']

theorem level_zero (n : ℕ) : level (0 : Fin (n+1)) = 0 := by simp [level]

theorem level_strict (hn : 0 < n) : StrictMono (@level n) := by
  intro i j hij
  have ht : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ ht (by positivity) (by decide)) (by positivity)

theorem adjacent (hn : 0 < n) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin n, level i.castSucc ≤ x ∧ x ≤ level i.succ := by
  let S := univ.filter (fun i : Fin (n+1) => level i ≤ x)
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,(level_zero _).le.trans hx.1⟩⟩
  let k := S.max' hs
  have hk := (mem_filter.mp (S.max'_mem hs)).2
  by_cases he : k.val = n
  · have ht : k = Fin.last n := Fin.ext he
    have hx' : 1 ≤ x := (level_top hn).ge.trans (ht ▸ (show level k ≤ x from hk))
    let i : Fin n := ⟨n-1,by omega⟩
    have hi : i.succ = Fin.last n := Fin.ext (by simp [i];omega)
    exact ⟨i,((level_strict hn).monotone (Fin.le_last _)).trans ((level_top hn).le.trans hx'),
      hi.symm ▸ hx.2.trans (level_top hn).ge⟩
  let i : Fin n := ⟨k.val,by omega⟩
  refine ⟨i,hk,?_⟩
  by_contra! h
  have hh : i.succ ≤ k := le_max' S _ (mem_filter.mpr ⟨mem_univ _,h.le⟩)
  exact (Nat.not_succ_le_self k.val) hh

theorem coord_strict (b : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) :
    coord b x < coord b y := by
  cases b
  · exact hy
  exact sqrt_lt_sqrt hx hy

structure AxisData (n : ℕ) (b : Bool) (x : ℝ) where
  idx : Bool → Fin (n+1)
  prob : Bool → ℝ
  nn : ∀ j, 0 ≤ prob j
  one : ∑ j, prob j = 1
  mean : ∑ j, prob j * coord b (level (idx j)) = coord b x
  zero : x = 0 → ∀ j, idx j = 0
  top : x = 1 → ∀ j, idx j = Fin.last n

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
