"""Uniform cutoff, pointwise risk roots, and an exact two-law probe budget."""
import renewal_qec as rq

study = rq.RepetitionStudy(k=2, fault_rate=.03, recurrence_interval=(.03, .75))
print("interval cutoff:", study.recurrence_cutoff())
print("endpoint exponents:", study.logical_error_exponents())
for d, risk in study.relative_excess([3, 5, 7, 9]).items():
    print("distance", d, "two-law relative excess", float(risk))
budget = study.calibration_budget(distance=5, target_excess=.10)
assert budget == 26
print("independent two-site probes required for 10% relative excess:", budget)
print("95% recurrence interval from 70 positives in 1000 probes:",
      study.recurrence_confidence_interval(70, 1000))
