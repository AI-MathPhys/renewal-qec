import RenewalQEC.GWordDecode
import RenewalQEC.GWordOracle
import RenewalQEC.GFlagLaw

/-! # C.4. Uniform probability of failing to reconstruct the calibration words -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


def gain (v : ℝ) := √(a v)/√(1-a v)
def certificate (v : ℝ) (x : Pattern 2 m) := ∏ i, bias (gain v) (x i)

theorem gain_bound (hv : v ∈ J) : 1 ≤ gain v := by
  obtain ⟨hl,hu⟩ := (ranges hv).1
  rw [gain,one_le_div (sqrt_pos.mpr (by linarith))]
  exact sqrt_le_sqrt (by linarith)

theorem cert_nn (hv : v ∈ J) (x : Pattern 2 m) : 0 ≤ certificate v x := by
  have hh : 0 ≤ gain v := zero_le_one.trans (gain_bound hv)
  exact prod_nonneg fun i _ => ite_nonneg (inv_nonneg.mpr hh) hh

theorem bias_mean (hv : v ∈ J) :
    ∑ i, law v i * bias (gain v) i = 2*√(a v*(1-a v)) := by
  obtain ⟨al,au⟩ := (ranges hv).1
  have h : ∑ i, law v i = 1 := source_one (by decide : 0 < 2) _ _
  have he : law v zero = a v := quiet v
  have hx (i : Site 2) : law v i*bias (gain v) i =
      law v i*gain v + if i = zero then law v i*((gain v)⁻¹-gain v) else 0 := by
    rw [bias]
    split <;> ring
  rw [sum_congr rfl fun i _ => hx i,sum_add_distrib,← sum_mul,h]
  simp only [sum_ite_eq',mem_univ,if_true,he,one_mul]
  have ha : 0 < a v := by linarith
  have hb : 0 < 1-a v := by linarith
  rw [gain,sqrt_mul ha.le]
  field_simp
  rw [sq_sqrt ha.le,sq_sqrt hb.le]
  ring

theorem mean_cert (hv : v ∈ J) (m : ℕ) :
    ∑ x : Pattern 2 m, iidMass (law v) x * certificate v x =
      (2*√(a v*(1-a v)))^(2*m+1) := by
  simp only [certificate,iidMass,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Places m => fun i => law v i*bias (gain v) i)]
  simp only [bias_mean hv,prod_const,card_univ,Fintype.card_fin]

def full (m k : ℕ) := samples (samples (source 2 0.03) (2*m+1)) k

def report (x : Fin k → Pattern 2 m) (i : Fin k) := clean (x i)
def rebuilt (s : Fin k → Row 2 m) (i : Fin k) := restore (s i)

theorem charge (hv : v ∈ J) (x : Fin k → Pattern 2 m)
    (he : rebuilt (report x) ≠ x) : 1 ≤ ∑ i, certificate v (x i) := by
  have h : ∃ i, ¬ good (x i) := by
    by_contra! h
    exact he (funext fun i => restore_good (h i))
  obtain ⟨i,hi⟩ := h
  exact (majorize (gain_bound hv) _ hi).trans (single_le_sum
    (f := fun j => certificate v (x j)) (fun j _ => cert_nn hv _) (mem_univ i))

theorem union_bound (hv : v ∈ J) (m k : ℕ) :
    ∑ x, full m k v x * (∑ i, certificate v (x i)) =
      k*(2*√(a v*(1-a v)))^(2*m+1) := by
  have h (i : Fin k) : ∑ x, full m k v x * certificate v (x i) =
      (2*√(a v*(1-a v)))^(2*m+1) := by
    have hh := Surface.Square.marginal_product (fun _ : Fin k =>
      fun x : Pattern 2 m => iidMass (law v) x) (fun _ => iid_one (source_one
        (by decide : 0 < 2) 0.03 v)) (fun _ : Fin 1 => i)
        (fun _ _ _ => Subsingleton.elim _ _) (fun _ => certificate v)
    simpa only [Fin.prod_univ_one,mean_cert hv] using hh
  simp only [mul_sum]
  rw [sum_comm,sum_congr rfl (fun i _ => h i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem failure (hv : v ∈ J) (m : ℕ) (hk : k ≤ 2) :
    (∑ x, if rebuilt (report x) ≠ x then full m k v x else 0) ≤ 2*0.57^(2*m+1) := by
  obtain ⟨al,au⟩ := (ranges hv).1
  have ha : 0 < a v := by linarith
  have hb : 0 < 1-a v := by linarith
  have h1 : 2*√(a v*(1-a v)) ≤ 0.57 := by
    have hh : √(a v*(1-a v)) ≤ 0.285 := sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
    linarith
  refine le_trans ?_ ((union_bound hv m k).le.trans
    (mul_le_mul (by exact_mod_cast hk : (k:ℝ) ≤ 2)
      (pow_le_pow_left₀ (by positivity) h1 _) (by positivity) (by norm_num)))
  refine sum_le_sum fun x _ => ?_
  have hp : 0 ≤ full m k v x :=
    (((model.source_sampling interiorJ).samples_ok _).samples_ok _ v hv).1 x
  split
  · rename_i h
    exact le_mul_of_one_le_right hp (charge hv x h)
  exact mul_nonneg hp (sum_nonneg fun _ _ => cert_nn hv _)

end
end RenewalQEC.Distance.TwoRecords.Words
