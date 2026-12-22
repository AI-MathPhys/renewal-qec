import RenewalQEC.IntervalSplit

/-! # A sign test for the exact class margins on a tilted window -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset
variable {K m : ℕ} {p : ℝ}

def odds (a b : ℝ) := log a - log b
def score (P : Law K m p) (r : Counts) :=
  ((r.1:ℝ)-r.2.1)*odds P.a P.b + ((r.2.2.1:ℝ)-r.2.2.2)*odds P.c P.b

def primary (P : Law K m p) (r : Counts) := mon r P.a P.b P.c P.b
def opposite (P : Law K m p) (r : Counts) := mon r P.b P.a P.b P.c

theorem score_eq (P : Law K m p) (r : Counts) :
    score P r = log (primary P r) - log (opposite P r) := by
  have ha := P.posA
  have hb := P.hb
  have hc := P.hc
  unfold score odds primary opposite mon
  repeat rw [log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  ring

theorem score_pos (P : Law K m p) (r : Counts) :
    0 < primary P r ∧ 0 < opposite P r := by
  have ha := P.posA
  have hb := P.hb
  have hc := P.hc
  unfold primary opposite mon
  constructor <;> positivity

theorem margins (P : Law K m p) (r : Counts)
    (hx : r.2.2.1 ≤ r.1) (hy : r.2.2.2 ≤ r.2.1) :
    (log 4 ≤ score P r → √(primary P r*opposite P r) ≤ margin P r) ∧
    (score P r ≤ -log 4 → √(primary P r*opposite P r) ≤ -margin P r) := by
  have ha := P.posA
  have hb := P.hb
  have hc := P.hc
  have he : P.c ≤ P.a := by linarith [P.hp,P.hc',P.ha]
  have swap (i j : ℕ) (h : j ≤ i) : P.c^i * P.a^j ≤ P.a^i * P.c^j := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,pow_add]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le he l)
      (by positivity : 0 ≤ P.a^j*P.c^j)]
  have hl : 0 ≤ mon r P.c P.b P.a P.b := by unfold mon; positivity
  have hr : 0 ≤ mon r P.b P.c P.b P.a := by unfold mon; positivity
  have h1 : mon r P.c P.b P.a P.b ≤ primary P r := by
    unfold primary mon
    linarith [mul_le_mul_of_nonneg_right (swap _ _ hx)
      (by positivity : 0 ≤ P.b^r.2.1 * P.b^r.2.2.2)]
  have h2 : mon r P.b P.c P.b P.a ≤ opposite P r := by
    unfold opposite mon
    linarith [mul_le_mul_of_nonneg_right (swap _ _ hy)
      (by positivity : 0 ≤ P.b^r.1 * P.b^r.2.2.1)]
  obtain ⟨hu,hv⟩ := score_pos P r
  have aux {u v : ℝ} (h : 0 < u) (h' : 0 < v) (hg : log 4 ≤ log u-log v) :
      √(u*v) ≤ u-2*v := by
    have hm : 4*v ≤ u := (log_le_log_iff (by positivity) h).mp (by
      rw [log_mul (by norm_num) h'.ne']; linarith)
    exact sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ u-v by linarith)]⟩
  rw [score_eq]
  change (_ → _ ≤ primary P r + mon r P.c P.b P.a P.b -
      (mon r P.b P.c P.b P.a + opposite P r)) ∧
    (_ → _ ≤ -(primary P r + mon r P.c P.b P.a P.b -
      (mon r P.b P.c P.b P.a + opposite P r)))
  constructor <;> intro h
  · linarith [aux hu hv h]
  · rw [mul_comm]
    linarith [aux hv hu (by linarith)]

def ratio (a c : ℝ) := √a/(√a+√c)

theorem ratio_range {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ratio a c ∈ Set.Ioo (0:ℝ) 1 := by
  unfold ratio
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by simp; positivity)⟩

theorem tilt_eq (P : Law K m p) (i j l t : ℕ) :
    √(primary P (i,j,l,t)*opposite P (i,j,l,t)) * 2^(i+j+l+t) =
    P.aff^(i+j+l+t)*mass (ratio P.a P.c) (i+j) (l+t) := by
  have ha := P.posA
  have hb := P.hb
  have hc := P.hc
  have h0 : 1-ratio P.a P.c = √P.c/(√P.a+√P.c) := by unfold ratio; field_simp; ring
  have h1 : √(primary P (i,j,l,t)*opposite P (i,j,l,t)) =
      (√P.a*√P.b)^(i+j)*(√P.c*√P.b)^(l+t) := by
    rw [← sqrt_sq (show 0 ≤ (√P.a*√P.b)^(i+j)*(√P.c*√P.b)^(l+t) by positivity)]
    congr 1
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (i+j) 2,Nat.mul_comm (l+t) 2,
      pow_mul,pow_mul,mul_pow,mul_pow (√P.c),sq_sqrt ha.le,sq_sqrt hb.le,sq_sqrt hc.le]
    simp only [primary,opposite,mon,mul_pow,pow_add]
    ring
  rw [h1,mass,h0,ratio,Law.aff,show i+j+l+t=i+j+(l+t) by omega]
  simp only [pow_add,mul_pow,div_pow]
  field_simp

end
end RenewalQEC.Distance.Interval
