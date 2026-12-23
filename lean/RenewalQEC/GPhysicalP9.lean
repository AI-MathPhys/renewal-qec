import RenewalQEC.GActualConvolution

/-! # G.5. P9 on the physical square, retaining all noncontact terminal checks -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem forget {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (f : X → Y) :
    SuppG.moment a b (1/2) ≤ ∑ y, √(bill a f y*bill b f y) := by
  let c (x : X) (y : Y) := if f x = y then (1:ℝ) else 0
  have he (u : X → ℝ) (y : Y) : ∑ x, c x y*u x = bill u f y := by
    simp [c,bill]
  have hc := (channel (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1)
    ha hb (K := c) (fun _ _ => ite_nonneg zero_le_one le_rfl) (by simp [c])
    (fun y => (he a y).le) (fun y => (he b y).le)).1
  refine hc.trans_eq (sum_congr rfl fun y _ => ?_)
  have hn : 0 ≤ bill a f y := sum_nonneg fun _ _ => ite_nonneg (ha _) le_rfl
  rw [sqrt_mul hn,sqrt_eq_rpow,sqrt_eq_rpow,show (1:ℝ)-1/2 = 1/2 by norm_num]

def A (p q r : ℝ) (s : Obs m) := Surface.exterior (E p q r) s
def J (v w q : ℝ) (s : Obs m) :=
  line (Line.joint v q 0) (fun x => Line.joint w q 0 (Line.opposite x)) s

theorem physical_P9 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (m : ℕ) :
    H m p v w q r (1/2) ≤ ∑ s : Obs m, A p q r s * J v w q s := by
  have he := forget (mass_nonneg h (m := m))
    (fun o => mass_nonneg {h with recur := hw} (opposite o)) project
  rw [Fintype.sum_prod_type] at he
  simp only [reduced_left,reduced_right] at he
  exact he.trans (P9 (E_nn h) (fun x => (Line.joint_pos (reference h hq) x).le)
    (fun x => (Line.joint_pos (reference {h with recur := hw} hq) (Line.opposite x)).le))

theorem unshifted (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (m : ℕ) :
    J v w q (0 : Obs m) = Line.H (side m) v w q 0 (1/2) := by
  have hv := reference h hq
  rw [side,Line.H_joint hv (reference {h with recur := hw} hq) (by constructor <;> norm_num)]
  refine sum_congr rfl fun x _ => ?_
  rw [sub_zero,sqrt_mul (Line.joint_pos hv x).le,sqrt_eq_rpow,sqrt_eq_rpow,
    show (1:ℝ)-1/2 = 1/2 by norm_num]

end
end RenewalQEC.Distance.Surface.Square.Column
