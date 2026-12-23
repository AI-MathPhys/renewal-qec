import RenewalQEC.GOracleBlock

/-! # G.5. Physical Bayes risk and lower bound from sufficiently many copies -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology SuppG
open scoped Classical
variable {p v q r c : ℝ} {M k N : ℕ}

def table (m : ℕ) (p v q r : ℝ) (y : Data m) (l : Bool) :=
  mass p v q r (y,l)

def optimal (m : ℕ) (p v q r : ℝ) := bayesRisk (table m p v q r)

theorem optimal_pos (h : Params p v q r) (hq : q ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) :
    0 < optimal m p v q r := by
  rw [optimal,bayesRisk_bool]
  exact sum_pos (fun _ _ => lt_min (attainable h hq _) (attainable h hq _)) univ_nonempty

theorem twice_optimal (m : ℕ) (p v q r : ℝ) :
    2*optimal m p v q r =
      ∑ o : Out m, min (mass p v q r o) (mass p v q r (opposite o)) := by
  rw [optimal,bayesRisk_bool,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [table,Fintype.sum_bool,opposite,Bool.not_true,Bool.not_false]
  rw [two_mul,min_comm (mass p v q r (y,true))]

theorem optimal_upper (h : Params p v q r) (m : ℕ) :
    optimal m p v q r ≤ H m p v v q r (1/2) := by
  have hn : 0 ≤ optimal m p v q r := by
    rw [optimal,bayesRisk_bool]
    exact sum_nonneg fun _ _ => le_min (mass_nonneg h _) (mass_nonneg h _)
  refine (show optimal m p v q r ≤ 2*optimal m p v q r by linarith).trans ?_
  rw [twice_optimal]
  exact sum_le_sum fun _ _ => (between (by constructor <;> norm_num :
    (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1) (mass_nonneg h _) (mass_nonneg h _)).1

theorem optimal_lower (T : Block p v v q r) (h : Params p v q r)
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (D : Placement (fun _ : Fin k => T) M N c) :
    c^N * overlap T.A T.B k ≤ 2*optimal M p v q r := by
  have h1 := D.risk h h.recur ⟨hc.1.le,hc.2⟩ zero_le_one zero_le_one
  simp only [one_mul] at h1
  rw [twice_optimal]
  exact h1

theorem large_placement (T : Block p v v q r) (h : Params p v q r)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ∃ d ∈ Set.Ioc (0:ℝ) 1, ∀ K : ℕ, ∀ᶠ M : ℕ in atTop,
      ∃ k : ℕ, K ≤ k ∧ k * height T.cut ≤ side M ∧
        d^endBudget T.cut * overlap T.A T.B k ≤ 2*optimal M p v q r := by
  obtain ⟨d,hd,ha,hb⟩ := affordable_both h h.recur hq
  refine ⟨d,hd,fun K => ?_⟩
  let n := height T.cut
  have hp : 0 < n := Nat.cast_pos.mp T.size
  filter_upwards [eventually_ge_atTop T.width,eventually_ge_atTop (n+1),
    eventually_ge_atTop ((K+1)*n+5)] with M hm hn hk
  obtain ⟨R,hs,hr,hc⟩ := rail_exists T.order hm hn
  obtain ⟨D⟩ := plan_placement T R.plan (R.legal hs) hc ha hb
  refine ⟨2*R.pairs,?_,?_,optimal_lower T h hd D⟩
  · have hlarge := R.pins
    change R.n = n at hr
    rw [hr] at hlarge
    have low : 2*M+1 ≤ R.plan.capRows.card + (2*R.pairs)*n := by
      let S := univ.image (fun z : R.Slot =>
        (⟨R.index z,lt_of_lt_of_le (R.band z).2 R.room⟩ : Axis M))
      have he : (univ : Finset (Axis M)) ⊆ R.plan.capRows ∪ S := by
        intro a _
        by_cases hl : a.val < R.start ∨ R.finish ≤ a.val
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,R.skip_row a hl⟩)
        obtain ⟨z,hz⟩ := R.cover (a := a.val) (by omega) (by omega)
        exact mem_union_right _ (mem_image.mpr ⟨z,mem_univ _,Fin.ext hz⟩)
      have ht := (card_le_card he).trans (card_union_le _ _)
      have hs' : S.card ≤ (2*R.pairs)*n := by
        rw [← hr]
        simpa only [card_univ,Rail.Slot,Rail.Count,Fintype.card_prod,Fintype.card_fin]
          using (show S.card ≤ (univ : Finset R.Slot).card from card_image_le)
      simpa only [Axis,card_univ,Fintype.card_fin] using ht.trans (Nat.add_le_add_left hs' _)
    have hc' : R.plan.capRows.card ≤ 2*n+2+4 := by
      have hcap : R.plan.capRows.card * (2*T.width+1) ≤
          (2*n+2)*(2*T.width+1)+2*(T.width+1)*2 :=
        (Nat.le_add_right _ _).trans hc
      have hmul : R.plan.capRows.card * (2*T.width+1) ≤ (2*n+2+4)*(2*T.width+1) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    by_contra! hk'
    have hui := Nat.mul_le_mul_right n hk'.le
    rw [Nat.succ_mul] at hk
    omega
  rw [← hr,side]
  exact (Nat.le_add_left _ _).trans R.room

end
end RenewalQEC.Distance.Surface.Square
