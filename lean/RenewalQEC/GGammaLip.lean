import RenewalQEC.GPhysicalRates

/-! # G.5. Stability of the normalized minimum, uniformly over tilt -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {p v w q r x y a b t : ℝ}

theorem minimum_lip {f g : ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f rangeT) (hg : ContinuousOn g rangeT)
    (h : ∀ t ∈ rangeT, |f t-g t| ≤ C) :
    |least f-least g| ≤ C := by
  obtain ⟨u,hu,hm⟩ := minimum_exists hf
  obtain ⟨v,hv,hn⟩ := minimum_exists hg
  rw [least_eq hu hm,least_eq hv hn,abs_le]
  have ha : f u ≤ f v := hm hv
  have hb : g v ≤ g u := hn hu
  exact ⟨by linarith [(abs_le.mp (h u hu)).1],by linarith [(abs_le.mp (h v hv)).2]⟩

theorem affine_lip {f g : ℝ → ℝ} {B C D : ℝ} (ht : t ∈ rangeT)
    (hf : |f t-g t| ≤ B) (ha : |v-x| ≤ C) (hb : |w-y| ≤ D) :
    |normalized f v w t-normalized g x y t| ≤ B+C+D := by
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ht
  have hu := sub_nonneg.mpr ht'.2
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 ht'.1
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 ht'.1
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hu
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hu
  have h5 := mul_le_of_le_one_left ((abs_nonneg _).trans ha) ht'.2
  have h6 := mul_le_of_le_one_left ((abs_nonneg _).trans hb) (sub_le_self (1:ℝ) ht'.1)
  rw [abs_le] at hf ⊢
  unfold normalized
  constructor <;> linarith

theorem gamma_cont_t (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ContinuousOn (gammaObj p v w q r) rangeT :=
  normalized_cont (ceiling_cont h hw hq hh hr) _ _

theorem gamma_q (hp : valid p 0.03) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hl : r ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ha : 0 < a) (hb : b < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |gamma p v w x r-gamma p v w y r| ≤ D*|x-y| := by
  obtain ⟨A,hA,h1⟩ := physical_q hp hv hw hl hh hr ha hb
  obtain ⟨B,hB,h2⟩ := physical_q hp hv hv hl hh hr ha hb
  obtain ⟨C,hC,h3⟩ := physical_q hp hw hw hl hh hr ha hb
  have hc (z) (hz : z ∈ Set.Icc a b) : ContinuousOn (gammaObj p v w z r) rangeT := by
    have hi : z ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans_le hz.1,by linarith [hz.2]⟩
    exact gamma_cont_t ⟨hp,hv,⟨hi.1.le,hi.2.le⟩,hl⟩ hw hi hh hr
  have ht : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  refine ⟨A+B+C,by positivity,fun x hx y hy => minimum_lip (hc x hx) (hc y hy) ?_⟩
  intro t hu
  rw [add_mul,add_mul]
  exact affine_lip hu (h1 t hu y hy x hx) (h2 _ ht y hy x hx) (h3 _ ht y hy x hx)

end
end RenewalQEC.Distance.Surface.Square
