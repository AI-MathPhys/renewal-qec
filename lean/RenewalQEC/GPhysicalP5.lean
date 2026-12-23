import RenewalQEC.GRailValid

/-! # G.5. Fixed-block repetition and the physical tilted moment limit -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {p v w q r t : ℝ} {m M : ℕ} {c : Choice m}

def endBudget (c : Choice m) :=
  (2*height c+2)*(2*m+1) + 2*(m+1)*2

theorem rail_exists (ho : c.1.1 ≤ c.1.2) (hm : m ≤ M) (hn : height c + 1 ≤ M) :
    ∃ R : Rail c M, 0 < R.start ∧ R.n = height c ∧
      R.plan.budget ≤ endBudget c := by
  let n := height c
  have hp : 0 < n := Nat.sub_pos_of_lt (Nat.lt_succ_of_le ho)
  have hs : c.1.1.val+n = c.1.2.val+1 := by
    have hh : c.1.1.val ≤ c.1.2.val := ho
    unfold n height
    omega
  obtain ⟨a,ha,hb,hc⟩ : ∃ a, 0 < a ∧ a ≤ 2 ∧ aligned m M c.1.1.val a := by
    by_cases h : aligned m M c.1.1.val 1
    · exact ⟨1,by decide,by decide,h⟩
    exact ⟨2,by decide,by decide,by unfold aligned at *; omega⟩
  let k := (M-1)/n
  have hk : 0 < k := Nat.div_pos (by unfold n; omega) hp
  have hu : (2*k)*n ≤ 2*(M-1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  have hd : a + (2*k)*n ≤ 2*M+1 := by omega
  let R : Rail c M := ⟨hm,n,hs,hp,a,hc,k,hk,hd⟩
  have he := Nat.mod_lt (M-1) hp
  have hf : (M-1)%n + k*n = M-1 := by
    rw [Nat.mul_comm k]
    exact Nat.mod_add_div _ _
  have hh : R.plan.capRows.card + 2*(k*n) ≤ 2*M+1 := by
    rw [← Nat.mul_assoc]
    exact R.pins
  have hrows : R.plan.capRows.card ≤ 2*height c+2 := by
    change R.plan.capRows.card ≤ 2*n+2
    omega
  exact ⟨R,ha,rfl,Nat.add_le_add (Nat.mul_le_mul_right _ hrows)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ R.marked))⟩

theorem repeatable (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (T : Block p v w q r) : Repeatable T := by
  obtain ⟨d,hd,ha,hb⟩ := affordable_both h hw hq
  refine ⟨d,hd,endBudget T.cut,?_⟩
  filter_upwards [eventually_ge_atTop T.width,eventually_ge_atTop (height T.cut+1)]
    with M hm hn
  obtain ⟨R,hs,hr,hc⟩ := rail_exists T.order hm hn
  refine ⟨2*R.pairs,?_,plan_placement T R.plan (R.legal hs) hc ha hb⟩
  rw [← hr,side]
  exact (Nat.le_add_left _ _).trans R.room

theorem physical_P5 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (T : Block p v w q r) (b : ℝ) (hb : b < T.g t) :
    ∀ᶠ M : ℕ in atTop, b < normLog M p v w r t q :=
  (repeatable h hw hq T).lower h hw ht b hb

theorem physical_P4 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun m => normLog m p v w r t q) atTop (𝓝 (ceiling p v w q r t)) :=
  limit_of_placements h hw hh hr ht (repeatable h hw hq)

theorem physical_q {a b : ℝ} (hp : valid p 0.03) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hl : r ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ha : 0 < a) (hb : b < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |ceiling p v w y r t-ceiling p v w x r t| ≤ D*|y-x| := by
  refine limit_q hp hv hw hl hh hr ha hb (fun t q => ceiling p v w q r t) ?_
  intro t ht q hq
  have he : q ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans_le hq.1,by linarith [hq.2]⟩
  exact physical_P4 ⟨hp,hv,⟨he.1.le,he.2.le⟩,hl⟩ hw he hh hr ht

end
end RenewalQEC.Distance.Surface.Square
