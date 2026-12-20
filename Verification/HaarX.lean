import Accuracy.Allocation.Test.HaarX
import Verification.Audit

/-! # Accuracy note S3.2, equation (alloc-x), with arbitrary finite memory -/

open Matrix QIT MeasureTheory
open QuantumSwitch.Accuracy.Allocation.Test QuantumSwitch.Accuracy.Score QuantumSwitch.Accuracy.Allocation.Test.HaarX

variable {I H : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype H] (o : I)

example {B : Type} [Fintype B] (V : Matrix B I ℂ) :
    (∫ U, mass (V * x o U) ∂unitaryHaarMeasure) = mass V / Fintype.card I :=
  HaarX.first o V

example (V : H → CMatrix I) :
    (∫ U, ∑ h, mass ((1 - x o U * (x o U)ᴴ) * V h * x o U) ∂unitaryHaarMeasure) =
      ((Fintype.card I:ℝ) / (Fintype.card I + 1)) * residual V :=
  second o V

run_cmd do
  for n in [ ``x_continuous,``x_iso,``x_mass,``x_norm,``reject_zero,``reject_idem,
    ``reject_norm,``projector_continuous,``projector_integrable,``mean_projector,``image_mass,
    ``HaarX.first,``single_pair,``fourth,``two_integrable,``mean_two,``split_test,``against_trace,
    ``accepted_mean,``first_integrable,``accepted_integrable,``reject_integrable,
    ``rejected_mean_one,``bell_mass,``residual_one,``residual_entries,``rejected_integrable,
    ``intermediate,``second,``residual_bound] do
    Verification.checkTheorem n
