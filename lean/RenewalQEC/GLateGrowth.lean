import RenewalQEC.GLateSelfL
import RenewalQEC.GLateSelfR
import RenewalQEC.GLate131
import RenewalQEC.GLate132
import RenewalQEC.GLate133

/-! # G.4–G.5. Physical bounds for the Late comparison -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

theorem Late_validL : Valid ((30:ℕ)/1000) (1/(125:ℕ)) (1/(125:ℕ)) := by
  constructor <;> norm_num

theorem Late_selfL :
    L ((30:ℕ)/1000) ((30:ℕ)/1000) (1/(125:ℕ)) (1/(125:ℕ)) (1/2) ≤
      ((↑(406829693253:ℕ):ℝ)/↑(1000000000000:ℕ)) :=
  Cert.upper LateOracleL_ready LateOracleL_ready Late_validL Late_validL
    (by decide) (by decide) (by decide) LateOracleL_mom LateOracleL_mom
    (by decide) LateSelfL_check

theorem Late_validR : Valid ((500:ℕ)/1000) (1/(125:ℕ)) (1/(125:ℕ)) := by
  constructor <;> norm_num

theorem Late_selfR :
    L ((500:ℕ)/1000) ((500:ℕ)/1000) (1/(125:ℕ)) (1/(125:ℕ)) (1/2) ≤
      ((↑(370873368912:ℕ):ℝ)/↑(1000000000000:ℕ)) :=
  Cert.upper LateOracleR_ready LateOracleR_ready Late_validR Late_validR
    (by decide) (by decide) (by decide) LateOracleR_mom LateOracleR_mom
    (by decide) LateSelfR_check

def LateModel := model LateLeft_ready LateRight_ready LateLeft_live LateRight_live
    Late_validL Late_validR

theorem Late_row131 : Rows LateModel
    ((↑(406829693253:ℕ):ℝ)/↑(1000000000000:ℕ)) ((↑(370873368912:ℕ):ℝ)/↑(1000000000000:ℕ))
    ((↑(131:ℕ):ℝ)/256) 1.00058750 1.00058753 := by
  have he := raw LateLeft_ready LateRight_ready LateLeft_live LateRight_live
    Late_validL Late_validR (m := 131) (S := 10000000000) (by decide) (by decide)
    Late131F_steps Late131G_steps (by decide) Late131_check
  refine Certificate.normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he <;> norm_num

theorem Late_row132 : Rows LateModel
    ((↑(406829693253:ℕ):ℝ)/↑(1000000000000:ℕ)) ((↑(370873368912:ℕ):ℝ)/↑(1000000000000:ℕ))
    ((↑(132:ℕ):ℝ)/256) 1.00043691 1.00043695 := by
  have he := raw LateLeft_ready LateRight_ready LateLeft_live LateRight_live
    Late_validL Late_validR (m := 132) (S := 10000000000) (by decide) (by decide)
    Late132F_steps Late132G_steps (by decide) Late132_check
  refine Certificate.normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he <;> norm_num

theorem Late_row133 : Rows LateModel
    ((↑(406829693253:ℕ):ℝ)/↑(1000000000000:ℕ)) ((↑(370873368912:ℕ):ℝ)/↑(1000000000000:ℕ))
    ((↑(133:ℕ):ℝ)/256) 1.00044212 1.00044216 := by
  have he := raw LateLeft_ready LateRight_ready LateLeft_live LateRight_live
    Late_validL Late_validR (m := 133) (S := 10000000000) (by decide) (by decide)
    Late133F_steps Late133G_steps (by decide) Late133_check
  refine Certificate.normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he <;> norm_num

theorem Late_growth : 1.00017 < exampleB 0.008 := by
  have hd := comparison LateLeft_ready LateRight_ready LateLeft_live LateRight_live
    Late_validL Late_validR
    (Cert.minor _ (by decide) (by decide) LateLeft_mom)
    (Cert.minor _ (by decide) (by decide) LateRight_mom)
  have hl := cover LateLeft_ready LateLeft_live Late_validL
  have hr := cover LateRight_ready LateRight_live Late_validR
  letI := pair_ne hl hr
  have he := conclude Late_validL Late_validR (d := 1.00017)
    (a := (↑(131:ℕ):ℝ)/256) (b := (↑(132:ℕ):ℝ)/256) (c := (↑(133:ℕ):ℝ)/256)
    (by norm_num [rangeT]) (by norm_num [rangeT]) (by norm_num) (by norm_num) (by norm_num)
    Late_selfL Late_selfR (nodes hl hr) hd Late_row131 Late_row132 Late_row133
    (by norm_num) (by norm_num) (by norm_num [max_def])
  norm_num at he
  unfold exampleB
  norm_num
  exact he

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
