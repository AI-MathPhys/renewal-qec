import RenewalQEC.GStrict

/-! # G.1. Exponential removal of within-law ambiguity and constant histories -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval Filter Topology
variable {K : ℕ} {p v w t B : ℝ}

def bad (U W : Boundary → ℝ) (n : ℕ) :=
  ∑ s, triple U (W ∘ toggle true) (U ∘ toggle s) n

def constants (U W : Boundary → ℝ) (n : ℕ) :=
  ∑ i, min (U i ^ n) ((W (toggle true i)) ^ n)

theorem negligible {r ε : ℝ} (hr : 0 ≤ r) (hl : r < B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, √((n:ℝ)+1)*r^n ≤ ε*B^n := by
  have hb := hr.trans_lt hl
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg hr hb.le)
    ((div_lt_one hb).mpr hl)).add (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hr hb.le) ((div_lt_one hb).mpr hl))
  rw [zero_add] at ht
  filter_upwards [ht.eventually_lt_const he] with n hn
  simp only [pow_one,div_pow,← mul_div_assoc,← add_div,div_lt_iff₀ (pow_pos hb n)] at hn
  have hs : √((n:ℝ)+1) ≤ (n:ℝ)+1 := (sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩)
  exact (mul_le_mul_of_nonneg_right hs (pow_nonneg hr _)).trans (by linarith)

theorem bad_small (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hne : v ≠ w) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hz : Z K p v w t = B) (hb : 1 ≤ B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, √((n:ℝ)+1)*bad (A K p v) (A K p w) n ≤ 2*ε*B^n := by
  obtain ⟨m,hd⟩ := (distance_grows K).exists
  let P := G.law hd hv
  let Q := G.law hd hw
  let U := mix P.scaled (Q.rival true) t
  let W := fun s => mix P.scaled (P.rival s) (1/2)
  have hu := mix_pos P.scaled_pos (Q.rival_pos true) t
  have hu' : ∑ i, U i = B := hz
  have h1 (s : Bool) : ∀ᶠ n : ℕ in atTop, √((n:ℝ)+1)*
      triple P.scaled (Q.rival true) (P.rival s) n ≤ ε*B^n := by
    have hw' := mix_pos P.scaled_pos (P.rival_pos s) (1/2)
    have h2 : ∑ i, W s i ≤ 1 := (P.half_sum s).le.trans
      ((div_le_one P.base_pos).mpr (le_max_right _ _))
    have hh : siteAffinity U (W s) < B := by
      rw [← hu']
      refine aff_le hu hw' (h2.trans (hb.trans_eq hu'.symm)) ?_
      intro h3
      have h4 : P.aff = P.base := (div_eq_one_iff_eq P.base_pos.ne').mp
        ((P.half_sum s).symm.trans (le_antisymm h2 (hb.trans_eq (hu'.symm.trans h3.symm))))
      have h5 : P.c ≠ Q.c := fun h => hne (mul_left_cancel₀ G.hp.ne' h)
      exact Law.distinct_tilts (G.physical hd hv) (G.physical hd hw) h5 h4 ht s
    have hn : 0 ≤ siteAffinity U (W s) := sum_nonneg fun _ _ => sqrt_nonneg _
    filter_upwards [negligible hn hh he] with n hs
    exact (mul_le_mul_of_nonneg_left (triple_cap P.scaled_pos (Q.rival_pos true)
      (P.rival_pos s) ⟨ht.1.le,ht.2.le⟩ n) (sqrt_nonneg _)).trans hs
  filter_upwards [h1 true,h1 false] with n hu hv
  change √((n:ℝ)+1)*(∑ s, triple P.scaled (Q.rival true) (P.rival s) n) ≤ _
  rw [Fintype.sum_bool]; linarith

theorem constant_small {U W : Boundary → ℝ} (hu : ∀ i, 0 < U i) (hw : ∀ i, 0 < W i)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hz : moment U (W ∘ toggle true) t = B)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, √((n:ℝ)+1)*constants U W n ≤ 4*ε*B^n := by
  let M := mix U (W ∘ toggle true) t
  have hp : ∀ i, 0 < M i := mix_pos hu (fun i => hw _) t
  have h (i : Boundary) : M i < B := by
    have hx : 0 < ∑ j ∈ univ.erase i, M j :=
      sum_pos (fun j _ => hp j) ⟨toggle true i,mem_erase.mpr
        ⟨by rcases i with ⟨_|_,_|_⟩ <;> decide,mem_univ _⟩⟩
    rw [← hz,← mix_sum]
    exact lt_add_of_pos_right (M i) hx |>.trans_eq (add_sum_erase _ M (mem_univ i))
  filter_upwards [eventually_all.mpr (fun i => negligible (hp i).le (h i) he)] with n hn
  unfold constants
  rw [mul_sum]
  calc
    _ ≤ ∑ _i : Boundary, ε*B^n := by
      refine sum_le_sum fun i _ => le_trans ?_ (hn i)
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      have hh := mix_bound hu (show ∀ i, 0 < (W ∘ toggle true) i from fun i => hw _)
        ⟨ht.1.le,ht.2.le⟩ (fun _ : Fin n => i)
      simpa only [iidMass,prod_const,card_univ,Fintype.card_fin] using hh
    _ = _ := by simp [Boundary]; ring

theorem Z_reverse (K : ℕ) (p v w t : ℝ) : Z K p w v (1-t) = Z K p v w t := by
  let e : Boundary ≃ Boundary := (show Function.Involutive (toggle true) from Law.twice true).toPerm
  unfold Z moment
  rw [← e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  change (A K p w (toggle true i))^(1-t)*(A K p v (toggle true (toggle true i)))^(1-(1-t)) = _
  rw [Law.twice,sub_sub_cancel,mul_comm]
  rfl

end
end RenewalQEC.Distance.SuppG
