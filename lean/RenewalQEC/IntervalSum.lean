import RenewalQEC.IntervalWindow

/-! # Summing the local conflicts with the physical oracle normalization -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset
variable {K m k j : ℕ} {p s q A R B D : ℝ} {P Q : Law K m p}

theorem witness_nn (P Q : Law K m p) (r : Counts) : 0 ≤ witness P Q r := by
  unfold witness
  by_cases h : 0 < r.1 ∧ 0 < r.2.1
  · rw [if_pos h]
    exact le_max_left _ _
  · rw [if_neg h]

def share (K : ℕ) (B D : ℝ) := D/(4*normCost K*factor B^2)

theorem share_pos (K : ℕ) (B : ℝ) (h : 0 < D) : 0 < share K B D := by
  unfold share normCost factor
  positivity

theorem Window.group_floor (W : Window P Q s q A R B D) (hn : k+j=2*m+1)
    (hw : |center q k j| ≤ s) :
    share K B D * mass q k j ≤ block k j (witness P Q) := by
  have hc := W.loss
  have hm := mass_pos W.prob k j
  have hf : 0 < factor B := by unfold factor; positivity
  have hK : 0 < normCost K := by unfold normCost; positivity
  let L := √((2:ℝ)*m+2)
  have hL : 0 < L := by unfold L; positivity
  have hs : 2 ≤ s := by linarith [W.large]
  have hu : L ≤ 2*s := by
    unfold L
    rw [sqrt_le_iff]
    constructor <;> nlinarith [W.size]
  have ht (t : ℕ) := W.single (t := t) hn hw
  refine le_trans ?_ (block_lower (c := D*mass q k j/(normCost K*factor B^2*L))
    (by positivity) (witness_nn P Q) (panel j s)
    (fun t h => (ht t h).1) (fun t h => (ht t h).2))
  unfold share
  have h : L ≤ 4*((panel j s).card:ℝ) := by linarith [panel_size j hs]
  field_simp
  linarith

theorem Window.total (W : Window P Q s q A R B D) :
    share K B D/2 ≤ quadSum (2*m+1) (witness P Q) := by
  let f := fun k j => block k j (witness P Q)/mass q k j
  have h : 0 < s := by linarith [W.large]
  have he : √(↑(2*m+1:ℕ):ℝ) = s := by push_cast; rw [W.size,sqrt_sq h.le]
  have hf (k j : ℕ) (_ : k+j=2*m+1) : 0 ≤ f k j := by
    apply div_nonneg _ (mass_pos W.prob k j).le
    unfold block split
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => mul_nonneg (by positivity) (witness_nn P Q _))
  refine (avg_lower (Nat.succ_pos (2*m)) W.prob (share_pos K B W.loss) f hf ?_).trans_eq ?_
  · intro k j hn hw
    change |center q k j| ≤ √(↑(2*m+1:ℕ):ℝ) at hw
    rw [he] at hw
    exact (le_div_iff₀ (mass_pos W.prob k j)).mpr (W.group_floor hn hw)
  · unfold avg quadSum split f
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [mul_comm (mass q _ _),div_mul_cancel₀ _ (mass_pos W.prob _ _).ne']

end
end RenewalQEC.Distance.Interval
