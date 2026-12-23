import RenewalQEC.GChargeSum

/-! # G.5. The physical catalogue, grouped by the number of used sites -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def level (m n : ℕ) := (catalogue m).filter fun c => c.card = n

theorem one_count (m : ℕ) : (level m 1).card ≤ 4 := by
  refine le_trans ?_ (short_size m)
  let f (u : Pos m) := ({u} : Support m)
  refine le_trans (b := ((short m).image f).card) (card_le_card ?_) card_image_le
  intro c hc
  obtain ⟨hs,hk⟩ := mem_filter.mp hc
  have ha : admissible c := (mem_filter.mp hs).2
  rcases ha.2.2 with ⟨u,hu,rfl⟩|⟨n,_,hn⟩
  · exact mem_image.mpr ⟨u,hu,rfl⟩
  omega

theorem long_count (m n : ℕ) : (level m (n+2)).card ≤ 16*side m*3^(n+1) := by
  refine le_trans (b := (candidates m (n+1)).card) (card_le_card ?_)
    ((candidates_bound m (n+1)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  intro c hc
  obtain ⟨hs,hk⟩ := mem_filter.mp hc
  have ha : admissible c := (mem_filter.mp hs).2
  rcases ha.2.2 with ⟨u,_,rfl⟩|⟨k,hm,hn⟩
  · rw [card_singleton] at hk; omega
  rwa [show n = k by omega]

theorem by_length (m : ℕ) (p q : ℝ) :
    (∑ c ∈ catalogue m, weightTrail p q c) =
      ∑ n ∈ range (Fintype.card (Pos m)), ((level m (n+1)).card:ℝ)*16*
        (4*√p/0.15)^(n+1)/(Surface.bridge q)^2 := by
  let f (s : Support m) := s.card-1
  have hf (c) (hc : c ∈ catalogue m) : f c ∈ range (Fintype.card (Pos m)) := by
    have ht := valid_size (mem_filter.mp hc).2
    have := card_le_univ c
    rw [mem_range]; unfold f; omega
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun n _ => ?_
  have he : ((catalogue m).filter fun c => f c = n) = level m (n+1) := by
    ext c
    simp only [level,mem_filter,f,catalogue,mem_univ,true_and]
    exact and_congr_right fun hc => by have := valid_size hc; omega
  rw [he]
  calc
    _ = ∑ _c ∈ level m (n+1), 16*(4*√p/0.15)^(n+1)/(Surface.bridge q)^2 := by
      refine sum_congr rfl fun c hc => ?_
      rw [weightTrail,(mem_filter.mp hc).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem length_budget (m : ℕ) (p q : ℝ) :
    (∑ c ∈ catalogue m, weightTrail p q c) ≤
      4*16*(4*√p/0.15)/(Surface.bridge q)^2 +
      ∑ i ∈ range (Fintype.card (Pos m)-1), ((level m (i+2)).card:ℝ)*16*
        (4*√p/0.15)^(i+2)/(Surface.bridge q)^2 := by
  have hn : 0 < Fintype.card (Pos m) := Fintype.card_pos
  rw [by_length]
  conv_lhs =>
    arg 1
    rw [← Nat.sub_add_cancel hn]
  rw [sum_range_succ',add_comm]
  refine add_le_add_left ?_ _
  simp only [zero_add,pow_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast one_count m) (by norm_num)) (by positivity)) (sq_nonneg _)

end
end RenewalQEC.Distance.Surface.Square.Column
