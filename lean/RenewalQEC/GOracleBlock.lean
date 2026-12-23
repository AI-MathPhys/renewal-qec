import RenewalQEC.GZLimit

/-! # G.5. Reversing the same-law lift and its product overlap -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology SuppG
open scoped Classical
variable {p v q r : ℝ}

def Block.reverse (T : Block p v v q r) (z : T.Input) : T.Input :=
  (shift T.cut z.1,z.2.2,z.2.1)

theorem Block.reverse_twice (T : Block p v v q r) : Function.Involutive T.reverse :=
  fun z => Prod.ext (shift_twice T.cut z.1) rfl

theorem Block.reverse_left (T : Block p v v q r) (z : T.Input) :
    T.A (T.reverse z) = T.B z := by
  let f := report T.cut.1.1 T.cut.1.2
  let a := @raw T.width p v q r
  have hb (i : Report T.width) :
      bill a (shifted T.cut) i = bill a f (shift T.cut i) := shifted_mass T.cut _
  have he (s : Trial T.width) (i : Report T.width) :
      shifted T.cut s = i ↔ f s = shift T.cut i :=
    ⟨fun h => by rw [← h]; exact (shift_twice T.cut (f s)).symm,
      fun h => by change shift T.cut (f s) = _; rw [h,shift_twice T.cut i]⟩
  change Match.cond a f (shift T.cut z.1) z.2.2 *
    Match.cond a (shifted T.cut) (shift T.cut z.1) z.2.1 *
    bill a f (shift T.cut z.1) =
    Match.cond a f z.1 z.2.1 * Match.cond a (shifted T.cut) z.1 z.2.2 *
    bill a (shifted T.cut) z.1
  simp only [Match.cond,he,hb,shift_twice T.cut _]
  rw [mul_comm (_ / _) (_ / _)]
  congr 1
  congr 1 <;> congr 1 <;> split <;> simp_all

theorem Block.reverse_right (T : Block p v v q r) (z : T.Input) :
    T.B (T.reverse z) = T.A z := by
  rw [← T.reverse_left,T.reverse_twice z]

theorem Block.affinity (T : Block p v v q r) (h : Params p v q r) :
    siteAffinity T.A T.B = blockH p v v q r (1/2) T.cut := by
  rw [← T.paired h h.recur (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1)]
  unfold siteAffinity moment
  refine sum_congr rfl fun z _ => ?_
  rw [sqrt_eq_rpow,mul_rpow (T.nn h h.recur z).1 (T.nn h h.recur z).2,
    show (1:ℝ)-1/2 = 1/2 by norm_num]

theorem Block.overlap_floor (T : Block p v v q r) (h : Params p v q r)
    {a : ℝ} (ha : 0 < a) (hu : a < blockH p v v q r (1/2) T.cut) :
    ∀ᶠ k : ℕ in atTop, a^k/2 ≤ overlap T.A T.B k := by
  rw [← T.affinity h] at hu
  obtain ⟨x,hx,hy,he⟩ := overlap_lower (fun z => (T.nn h h.recur z).1)
    (fun z => (T.nn h h.recur z).2) T.reverse_twice.toPerm
    T.reverse_left T.reverse_right ha hu
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hx hy).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)] with k hk
  refine le_trans ?_ (he k)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ha.le _)

end
end RenewalQEC.Distance.Surface.Square
