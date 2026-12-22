import RenewalQEC.GCentered

/-! # G.2. First absolute moments of the four endpoint counts -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
open Interval (Words wt join wt_sum wt_nonneg wt_join Concentrated kernel)
variable {μ g : Boundary → ℝ} {r : ℝ}

def residual (μ : Boundary → ℝ) (i j : Boundary) := (if j = i then 1 else 0) - μ i

def fluct {n : ℕ} (μ : Boundary → ℝ) (x : Words n) :=
  ∑ i, |total (residual μ i) x|

theorem fluct_join {n k : ℕ} (μ : Boundary → ℝ) (x : Words n) (y : Words k) :
    fluct μ (join n k (x,y)) ≤ fluct μ x + fluct μ y := by
  rw [fluct,fluct,fluct,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  change |∑ j, residual μ i (Fin.append x y j)| ≤ _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  exact abs_add_le _ _

theorem count_norm (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1) (n : ℕ) :
    ∑ x : Words n, wt μ x * fluct μ x ≤ 4*√((n:ℝ)+1) := by
  have hu (i : Boundary) : ∑ x : Words n, wt μ x * |total (residual μ i) x| ≤
      √((n:ℝ)+1) := by
    have hm : ∑ j, μ j * residual μ i j = 0 := by
      simp [residual,mul_sub,sum_sub_distrib,← sum_mul,hn]
    have hv : ∑ j, μ j * (residual μ i j)^2 ≤ 1 := by
      have hi : μ i ≤ 1 := (single_le_sum (fun j _ => hp j) (mem_univ i)).trans_eq hn
      refine le_trans ?_ hn.le
      refine sum_le_sum fun j _ => mul_le_of_le_one_right (hp j) ?_
      unfold residual
      split <;> nlinarith [hp i]
    let a := √((n:ℝ)+1)
    have ha : 0 < a := by unfold a; positivity
    apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
    have h : 2*a*(∑ x : Words n, wt μ x * |total (residual μ i) x|) ≤
        avg μ (residual μ i) n (fun s => s^2) + avg μ (residual μ i) n (fun _ => a^2) := by
      rw [avg,avg,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm,← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg hp x)
      nlinarith [sq_nonneg (|total (residual μ i) x|-a),sq_abs (total (residual μ i) x)]
    rw [second hn hm,const hn] at h
    change _ ≤ 2*a*a
    nlinarith only [h,show a^2 = (n:ℝ)+1 by unfold a; rw [sq_sqrt (by positivity)],
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]
  simp only [fluct,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun i _ => hu i).trans_eq (by simp [Boundary])

theorem kernel_nn {u : ℝ} (hu : 0 < u) : 0 ≤ kernel u :=
  le_min hu.le (by positivity)

theorem half_count (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hg : ∀ i, 0 < g i) (hs : Concentrated μ g r 1) (_hr : 0 < r)
    (n k : ℕ) (hk : n ≤ k+1) :
    r * (∑ x : Words n, ∑ y : Words k, wt μ x * wt μ y *
       kernel (wt g x*wt g y) * fluct μ x) ≤ 32 := by
  let a := √((k:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have hb : √((n:ℝ)+1) ≤ 2*a := by
    have he : (n:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hk
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)]
    unfold a
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  apply le_of_mul_le_mul_left _ ha
  refine le_trans (b := 4*∑ x : Words n, wt μ x * fluct μ x) ?_ ?_
  · simp only [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h := hs (Interval.wt_pos hg x) k
    rw [one_pow,mul_one] at h
    have hu := mul_le_mul_of_nonneg_left h
      (mul_nonneg (wt_nonneg hp x) (show 0 ≤ fluct μ x from sum_nonneg fun _ _ => abs_nonneg _))
    apply le_trans _ (hu.trans_eq (by ring))
    unfold a
    simp only [mul_sum]
    exact le_of_eq (sum_congr rfl fun y _ => by ring)
  · linarith only [count_norm hp hn n,hb]

theorem weighted_fluct (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hg : ∀ i, 0 < g i) (hs : Concentrated μ g r 1) (hr : 0 < r)
    (n k : ℕ) (he : n ≤ k+1) (he' : k ≤ n+1) :
    r*(∑ z : Words (n+k), wt μ z * kernel (wt g z) * fluct μ z) ≤ 64 := by
  have h := half_count hp hn hg hs hr n k he
  have h' := half_count hp hn hg hs hr k n he'
  rw [sum_comm] at h'
  rw [← (join n k).sum_comp,Fintype.sum_prod_type]
  refine le_trans ?_ ((add_le_add h h').trans_eq (by norm_num))
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hr.le
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [wt_join,wt_join,mul_comm (wt g y),mul_comm (wt μ y),← mul_add]
  exact mul_le_mul_of_nonneg_left (fluct_join μ x y) (mul_nonneg
    (mul_nonneg (wt_nonneg hp x) (wt_nonneg hp y)) (kernel_nn
      (mul_pos (Interval.wt_pos hg x) (Interval.wt_pos hg y))))

end
end RenewalQEC.Distance.SuppG
