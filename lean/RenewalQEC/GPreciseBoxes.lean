import RenewalQEC.GPreciseTest

/-! # G.1. Oracle constants for the two-candidate numerical tests -/
namespace RenewalQEC.Distance.OneRecord.Numerical
noncomputable section
open Real Finset Interval SuppG
open Narrow (B)
variable {x y a b c d e f v w : ℝ}

theorem inner_box {z : ℝ} (hh : 0 ≤ b) (hx : a^2 ≤ 4*z) (hy : 4*z ≤ b^2) :
    B a b (2*√z) := by
  have hz : 0 ≤ z := by nlinarith
  have he := sq_sqrt hz
  constructor <;> nlinarith only [hh,hx,hy,he,sqrt_nonneg z]

theorem box0 : B 0.335855810010928530 0.335855810010928560 (H 0.03) := by
  have hu : B 0.954410813015024467 0.954410813015024471 (TwoRecords.U 0.03) := by
    unfold TwoRecords.U; apply (B.cn _).sqrt <;> norm_num
  have hr : B 0.170587221092319806 0.170587221092319810 (TwoRecords.R 0.03) := by
    unfold TwoRecords.R; apply (B.cn _).sqrt <;> norm_num
  have hv : B 0.029999999999999998 0.030000000000000002 (TwoRecords.V 0.03) := by
    unfold TwoRecords.V; apply (B.cn _).sqrt <;> norm_num
  have hi : B 0.330617603887028373 0.330617603887028377 (2*√(0.03*(0.91+0.03*0.03))) := by
    apply inner_box <;> norm_num
  exact (cap_box hu hr hv hi (by norm_num) (by norm_num)).widen
    (by norm_num [max_def]) (by norm_num [max_def])

theorem box1 : B 0.332012738595108575 0.332012738595108605 (H 0.10) := by
  have hu : B 0.955510334847300328 0.955510334847300332 (TwoRecords.U 0.10) := by
    unfold TwoRecords.U; apply (B.cn _).sqrt <;> norm_num
  have hr : B 0.164316767251549832 0.164316767251549836 (TwoRecords.R 0.10) := by
    unfold TwoRecords.R; apply (B.cn _).sqrt <;> norm_num
  have hv : B 0.054772255750516609 0.054772255750516613 (TwoRecords.V 0.10) := by
    unfold TwoRecords.V; apply (B.cn _).sqrt <;> norm_num
  have hi : B 0.330998489422534976 0.330998489422534980 (2*√(0.03*(0.91+0.03*0.10))) := by
    apply inner_box <;> norm_num
  exact (cap_box hu hr hv hi (by norm_num) (by norm_num)).widen
    (by norm_num [max_def]) (by norm_num [max_def])

theorem box2 : B 0.334514573673554603 0.334514573673554633 (H 0.75) := by
  have hu : B 0.965660395791398290 0.965660395791398294 (TwoRecords.U 0.75) := by
    unfold TwoRecords.U; apply (B.cn _).sqrt <;> norm_num
  have hr : B 0.086602540378443863 0.086602540378443867 (TwoRecords.R 0.75) := by
    unfold TwoRecords.R; apply (B.cn _).sqrt <;> norm_num
  have hv : B 0.149999999999999998 0.150000000000000002 (TwoRecords.V 0.75) := by
    unfold TwoRecords.V; apply (B.cn _).sqrt <;> norm_num
  have hi : B 0.334514573673554616 0.334514573673554620 (2*√(0.03*(0.91+0.03*0.75))) := by
    apply inner_box <;> norm_num
  exact (cap_box hu hr hv hi (by norm_num) (by norm_num)).widen
    (by norm_num [max_def]) (by norm_num [max_def])

theorem box3 : B 0.331077951640818253 0.331077951640818283 (H 0.11461390630) := by
  have hu : B 0.955739722512881640 0.955739722512881644 (TwoRecords.U 0.11461390630) := by
    unfold TwoRecords.U; apply (B.cn _).sqrt <;> norm_num
  have hr : B 0.162977246298371354 0.162977246298371358 (TwoRecords.R 0.11461390630) := by
    unfold TwoRecords.R; apply (B.cn _).sqrt <;> norm_num
  have hv : B 0.058638018290184396 0.058638018290184400 (TwoRecords.V 0.11461390630) := by
    unfold TwoRecords.V; apply (B.cn _).sqrt <;> norm_num
  have hi : B 0.331077951640818266 0.331077951640818270 (2*√(0.03*(0.91+0.03*0.11461390630))) := by
    apply inner_box <;> norm_num
  exact (cap_box hu hr hv hi (by norm_num) (by norm_num)).widen
    (by norm_num [max_def]) (by norm_num [max_def])

theorem box4 : B 0.331077951640872621 0.331077951640872651 (H 0.11461390631) := by
  have hu : B 0.955739722513038586 0.955739722513038590 (TwoRecords.U 0.11461390631) := by
    unfold TwoRecords.U; apply (B.cn _).sqrt <;> norm_num
  have hr : B 0.162977246297450981 0.162977246297450985 (TwoRecords.R 0.11461390631) := by
    unfold TwoRecords.R; apply (B.cn _).sqrt <;> norm_num
  have hv : B 0.058638018292742463 0.058638018292742467 (TwoRecords.V 0.11461390631) := by
    unfold TwoRecords.V; apply (B.cn _).sqrt <;> norm_num
  have hi : B 0.331077951640872634 0.331077951640872638 (2*√(0.03*(0.91+0.03*0.11461390631))) := by
    apply inner_box <;> norm_num
  exact (cap_box hu hr hv hi (by norm_num) (by norm_num)).widen
    (by norm_num [max_def]) (by norm_num [max_def])

end
end RenewalQEC.Distance.OneRecord.Numerical
