import RenewalQEC.GIdealSelfL
import RenewalQEC.GIdealSelfR
import RenewalQEC.GIdeal129
import RenewalQEC.GIdeal130
import RenewalQEC.GIdeal131

/-! # G.4–G.5. Physical bounds for the Ideal comparison -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

theorem Ideal_validL : Valid ((30:ℕ)/1000) (1/(125:ℕ)) (1/(0:ℕ)) := by
  constructor <;> norm_num

theorem Ideal_selfL :
    L ((30:ℕ)/1000) ((30:ℕ)/1000) (1/(125:ℕ)) (1/(0:ℕ)) (1/2) ≤
      ((↑(388854179270:ℕ):ℝ)/↑(1000000000000:ℕ)) :=
  Cert.upper IdealOracleL_ready IdealOracleL_ready Ideal_validL Ideal_validL
    (by decide) (by decide) (by decide) IdealOracleL_mom IdealOracleL_mom
    (by decide) IdealSelfL_check

theorem Ideal_validR : Valid ((300:ℕ)/1000) (1/(125:ℕ)) (1/(0:ℕ)) := by
  constructor <;> norm_num

theorem Ideal_selfR :
    L ((300:ℕ)/1000) ((300:ℕ)/1000) (1/(125:ℕ)) (1/(0:ℕ)) (1/2) ≤
      ((↑(372507101355:ℕ):ℝ)/↑(1000000000000:ℕ)) :=
  Cert.upper IdealOracleR_ready IdealOracleR_ready Ideal_validR Ideal_validR
    (by decide) (by decide) (by decide) IdealOracleR_mom IdealOracleR_mom
    (by decide) IdealSelfR_check

def IdealModel := model IdealLeft_ready IdealRight_ready IdealLeft_live IdealRight_live
    Ideal_validL Ideal_validR

theorem Ideal_row129 : Rows IdealModel
    ((↑(388854179270:ℕ):ℝ)/↑(1000000000000:ℕ)) ((↑(372507101355:ℕ):ℝ)/↑(1000000000000:ℕ))
    ((↑(129:ℕ):ℝ)/256) 1.00050711 1.00050714 := by
  have he := raw IdealLeft_ready IdealRight_ready IdealLeft_live IdealRight_live
    Ideal_validL Ideal_validR (m := 129) (S := 10000000000) (by decide) (by decide)
    Ideal129F_steps Ideal129G_steps (by decide) Ideal129_check
  refine Certificate.normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he <;> norm_num

theorem Ideal_row130 : Rows IdealModel
    ((↑(388854179270:ℕ):ℝ)/↑(1000000000000:ℕ)) ((↑(372507101355:ℕ):ℝ)/↑(1000000000000:ℕ))
    ((↑(130:ℕ):ℝ)/256) 1.00040989 1.00040992 := by
  have he := raw IdealLeft_ready IdealRight_ready IdealLeft_live IdealRight_live
    Ideal_validL Ideal_validR (m := 130) (S := 10000000000) (by decide) (by decide)
    Ideal130F_steps Ideal130G_steps (by decide) Ideal130_check
  refine Certificate.normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he <;> norm_num

theorem Ideal_row131 : Rows IdealModel
    ((↑(388854179270:ℕ):ℝ)/↑(1000000000000:ℕ)) ((↑(372507101355:ℕ):ℝ)/↑(1000000000000:ℕ))
    ((↑(131:ℕ):ℝ)/256) 1.00047348 1.00047351 := by
  have he := raw IdealLeft_ready IdealRight_ready IdealLeft_live IdealRight_live
    Ideal_validL Ideal_validR (m := 131) (S := 10000000000) (by decide) (by decide)
    Ideal131F_steps Ideal131G_steps (by decide) Ideal131_check
  refine Certificate.normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he <;> norm_num

theorem Ideal_growth : 1.00028 < B 0.03 0.30 0.008 0 := by
  have hd := comparison IdealLeft_ready IdealRight_ready IdealLeft_live IdealRight_live
    Ideal_validL Ideal_validR
    (Cert.minor _ (by decide) (by decide) IdealLeft_mom)
    (Cert.minor _ (by decide) (by decide) IdealRight_mom)
  have hl := cover IdealLeft_ready IdealLeft_live Ideal_validL
  have hr := cover IdealRight_ready IdealRight_live Ideal_validR
  letI := pair_ne hl hr
  have he := conclude Ideal_validL Ideal_validR (d := 1.00028)
    (a := (↑(129:ℕ):ℝ)/256) (b := (↑(130:ℕ):ℝ)/256) (c := (↑(131:ℕ):ℝ)/256)
    (by norm_num [rangeT]) (by norm_num [rangeT]) (by norm_num) (by norm_num) (by norm_num)
    Ideal_selfL Ideal_selfR (nodes hl hr) hd Ideal_row129 Ideal_row130 Ideal_row131
    (by norm_num) (by norm_num) (by norm_num [max_def])
  norm_num at he
  norm_num
  exact he

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
