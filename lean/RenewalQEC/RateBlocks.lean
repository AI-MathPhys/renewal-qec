import RenewalQEC.RateMixture

/-! # Splitting a weighted square-root difference into independent blocks -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset

def join (n k : ℕ) : Words n × Words k ≃ Words (n+k) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd k i), fun i => z (Fin.natAdd n i))
  left_inv := by
    rintro ⟨x,y⟩
    simp [Fin.append_left,Fin.append_right]
  right_inv := by
    intro z
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; exact Fin.append_left _ _ j
    · intro j; exact Fin.append_right _ _ j

theorem wt_join {n k : ℕ} (f : Boundary → ℝ) (x : Words n) (y : Words k) :
    wt f (join n k (x,y)) = wt f x * wt f y := by
  change (∏ i, f (Fin.append x y i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,wt]

def err (a b : ℝ) := (√a-√b)^2

theorem err_split {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    err (a*c) (b*d) ≤ 2*(err a b*c+b*err c d) := by
  unfold err
  rw [sqrt_mul ha,sqrt_mul hb]
  have h := sq_nonneg ((√a-√b)*√c-√b*(√c-√d))
  have h1 := congrArg (fun z => z*(√a-√b)^2) (sq_sqrt hc)
  have h2 := congrArg (fun z => z*(√c-√d)^2) (sq_sqrt hb)
  linarith only [h,h1,h2]

def errSum (n : ℕ) (f h g : Boundary → ℝ) :=
  ∑ z : Words n, err (wt f z) (wt h z) * kernel (wt g z)

theorem wt_nonneg {n : ℕ} {f : Boundary → ℝ} (hf : ∀ i, 0 ≤ f i) (x : Words n) :
    0 ≤ wt f x := prod_nonneg fun _ _ => hf _

theorem wt_pos {n : ℕ} {g : Boundary → ℝ} (hg : ∀ i, 0 < g i) (x : Words n) :
    0 < wt g x := prod_pos fun _ _ => hg _

theorem err_sum {f h : Boundary → ℝ} {M E : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i)
    (h1 : ∑ i, f i = M) (h2 : ∑ i, h i = M) (h3 : ∑ i, √(f i*h i) = E)
    (n : ℕ) :
    ∑ z : Words n, err (wt f z) (wt h z) = 2*(M^n-E^n) := by
  have he (z : Words n) : err (wt f z) (wt h z) =
      wt f z + wt h z - 2*wt (fun i => √(f i*h i)) z := by
    have hu : wt (fun i => √(f i*h i)) z = √(wt f z * wt h z) := by
      unfold wt
      rw [← prod_mul_distrib,sqrt_prod _ (fun _ _ => mul_nonneg (hf _) (hh _))]
    rw [err,hu,sqrt_mul (wt_nonneg hf z),sub_sq,sq_sqrt (wt_nonneg hf z),
      sq_sqrt (wt_nonneg hh z)]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,wt_sum,h1,h2,h3]
  ring

theorem block_bound {f h g : Boundary → ℝ} {r M E : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i) (hg : ∀ i, 0 < g i)
    (h1 : ∑ i, f i = M) (h2 : ∑ i, h i = M) (h3 : ∑ i, √(f i*h i) = E)
    (hr : 0 < r)
    (hs : ∀ {u : ℝ}, 0 < u → ∀ k : ℕ,
      r * (√((k:ℝ)+1) * ∑ z : Words k, wt f z * kernel (u*wt g z)) ≤ 4*M^(k+1))
    (n k : ℕ) {s : ℝ} (hsk : s ≤ √((k:ℝ)+1)) :
    r*s*(∑ x : Words n, ∑ y : Words k,
      err (wt f x) (wt h x) * wt f y * kernel (wt g x*wt g y)) ≤
      8*(M^n-E^n)*M^(k+1) := by
  have hl := err_sum hf hh h1 h2 h3 n
  calc
    _ ≤ ∑ x : Words n, err (wt f x) (wt h x) * (4*M^(k+1)) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      let b := ∑ y : Words k, wt f y * kernel (wt g x*wt g y)
      have hb : 0 ≤ b := by
        refine sum_nonneg fun y _ => mul_nonneg (wt_nonneg hf y) ?_
        have hx := wt_pos hg x
        have hy := wt_pos hg y
        exact le_min (by positivity) (by positivity)
      have hu : r*(s*b) ≤ 4*M^(k+1) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsk hb) hr.le).trans (hs (wt_pos hg x) k)
      simp only [mul_assoc,← mul_sum]
      exact (show r*(s*(err (wt f x) (wt h x)*b)) = err (wt f x) (wt h x)*(r*(s*b)) by ring).le.trans
        (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    _ = _ := by rw [← sum_mul,hl]; ring

def Concentrated (f g : Boundary → ℝ) (r M : ℝ) : Prop :=
  ∀ {u : ℝ}, 0 < u → ∀ k : ℕ,
    r * (√((k:ℝ)+1) * ∑ z : Words k, wt f z * kernel (u*wt g z)) ≤ 4*M^(k+1)

theorem two_blocks {f h g : Boundary → ℝ} {r M E : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i) (hg : ∀ i, 0 < g i)
    (h1 : ∑ i, f i = M) (h2 : ∑ i, h i = M) (h3 : ∑ i, √(f i*h i) = E)
    (hr : 0 < r) (hs : Concentrated f g r M) (ht : Concentrated h g r M)
    (m : ℕ) :
    r*√((m:ℝ)+1)*errSum (2*m+1) f h g ≤ 32*M*(M^(2*m+1)-E^(2*m+1)) := by
  have he : 0 ≤ E := h3 ▸ sum_nonneg fun _ _ => sqrt_nonneg _
  have hem : E ≤ M := by
    have H := err_sum hf hh h1 h2 h3 1
    rw [pow_one,pow_one] at H
    linarith only [H,show 0 ≤ ∑ z : Words 1, err (wt f z) (wt h z) from
      sum_nonneg fun _ _ => sq_nonneg _]
  have hm := he.trans hem
  have h4 : ∑ i, √(h i*f i) = E := by simpa only [mul_comm] using h3
  let s := √((m:ℝ)+1)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have left := block_bound hf hh hg h1 h2 h3 hr hs m (m+1)
    (show s ≤ √(((m+1:ℕ):ℝ)+1) by unfold s; gcongr; omega)
  have right := block_bound hh hf hg h2 h1 h4 hr ht (m+1) m (le_refl s)
  let A (x : Words m) (y : Words (m+1)) :=
    err (wt f x) (wt h x) * wt f y * kernel (wt g x*wt g y)
  let B (y : Words (m+1)) (x : Words m) :=
    err (wt h y) (wt f y) * wt h x * kernel (wt g y*wt g x)
  have hb : errSum (m+(m+1)) f h g ≤ 2*((∑ x, ∑ y, A x y) + ∑ y, ∑ x, B y x) := by
    rw [errSum,← (join m (m+1)).sum_comp,Fintype.sum_prod_type,
      sum_comm (f := B),← sum_add_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun y _ => ?_
    simp only [wt_join,A,B]
    have hx := wt_pos hg x
    have hy := wt_pos hg y
    have hker : 0 ≤ kernel (wt g x*wt g y) := le_min (by positivity) (by positivity)
    have hsym : err (wt h y) (wt f y) = err (wt f y) (wt h y) := by rw [err,err,sub_sq_comm]
    rw [hsym,mul_comm (wt g y)]
    linarith only [mul_le_mul_of_nonneg_right (err_split (wt_nonneg hf x)
      (wt_nonneg hh x) (wt_nonneg hf y) (d := wt h y)) hker]
  rw [show 2*m+1=m+(m+1) by omega]
  have bound (n k : ℕ) : (M^n-E^n)*M^(k+1) ≤ M*(M^(n+k)-E^(n+k)) := by
    rw [pow_add M n k,pow_add E n k,pow_succ M k]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hem k)
      (by positivity : 0 ≤ M*E^n)]
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg hr.le hs0)).trans ?_
  have hrev := bound (m+1) m
  rw [Nat.add_comm (m+1) m] at hrev
  unfold A B
  linarith only [left,right,hrev,bound m (m+1)]

end
end RenewalQEC.Distance.Interval
