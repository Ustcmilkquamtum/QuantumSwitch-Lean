import Accuracy.Optimal.Moments.LongMoment
import Accuracy.Optimal.Moments.RecordEstimate
import Verification.Audit

/-! # Products of generators and the two column bounds of Draft 3 -/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Shared Optimal.Moments Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768

/- This type fixes the moment order before the prefix is chosen. The output
   dimension and direction in the second part can depend on the outcome. -/
example (A : ℝ) (ha : 1 ≤ A) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → 1 ≤ load q k → ∀ r : ℝ,
      0 ≤ r → r ≤ 1/Real.sqrt (k*load q k) →
      ∀ P : Chain k q, weight P.start ≤ 1 → P.Controlled A →
      ∀ D : P.Split, (∀ s, (D.slot s).Local A r) → ∀ c e : Bit, c ≠ e →
      (∀ u : Axes k, ∀ ω : ℂ, ‖ω‖ = 1 → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ δ*k →
        Real.sqrt (waveCost u c e (ω/(q:ℂ)) m P.run) ≤ C^m ∧
        Real.sqrt (sizeField ((wave u c e)^[m] P.run)) ≤ (C*q)^m) ∧
      (Real.log (2*k)^2 ≤ load q k → ∀ (Ω : Type) [MeasurableSpace Ω]
        (μ : Measure Ω) (Y : Ω → Register) (K : (z : Ω) → Matrix (Y z) P.Last ℂ),
        Integrable (fun z => (K z)ᴴ * K z) μ → (∫ z, (K z)ᴴ * K z ∂μ) ≤ 1 →
        ∀ v : Ω → Fin k → ℂ, (∀ z, weight (v z) = 1) →
        ∀ U : CMatrix (Fin k), Uᴴ * U = 1 →
          (∀ i, AEStronglyMeasurable (fun z => v z i) μ) →
          Integrable (fun z => P.reading c e (K z) (v z) U) μ ∧
          (∫ z, P.reading c e (K z) (v z) U ∂μ) ≤ B*(q:ℝ)^2) :=
  long_moment A ha

example :
  ∀ A : ℝ, 1 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.log (2*k)^2 ≤ load q k →
      ∀ (z : ℝ), 0 ≤ z → z ≤ 1/Real.sqrt (k*load q k) →
      ∀ (P : Chain k q), weight P.start ≤ 1 → P.Controlled A →
      ∀ (D : P.Split), (∀ s, (D.slot s).Local A z) →
      ∀ (K : P.Choice) (c e : Bit), c ≠ e →
        K.wordCost c e ≤ B * (q : ℝ)^2 :=
  log_prefix_estimate

example :
  ∀ A : ℝ, 1 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → 1 ≤ load q k →
      ∀ (P : Chain k q), weight P.start ≤ 1 → P.Controlled A → P.Split →
      ∀ (K : P.Choice) (c e : Bit), c ≠ e → ∀ V : Basis k,
        K.blockCost c e V ≤ B * (k : ℝ)^3 * load q k :=
  record_estimate

run_cmd do
  for n in [``Chain.Split.value_poly, ``Chain.Split.realize_state, ``Layers.action_adjoint,
    ``Layers.commutes, ``Column.existsAverage, ``Column.Average.mass_identity,
    ``Column.iterated_defect, ``Column.first_le, ``basic_kernel_le, ``basic_first,
    ``Axes.count_first, ``Axes.column_bound, ``aligned_norm, ``reversed_norm, ``Axes.joint_column,
    ``Probes.levels, ``Probes.level, ``Prepared.mixed, ``Prepared.form, ``Interference.push,
    ``Interference.double, ``Interference.orbit_bound, ``Axes.diagonal_test, ``Axes.cross_test,
    ``Axes.control_count, ``Axes.control_shear, ``Law.unified, ``Couple.grid_charge,
    ``Couple.column_charge, ``Couple.charge, ``Update.cancel_selected, ``Update.step,
    ``Slot.update, ``Slot.track_advance, ``Slot.Stage.pay, ``Chain.DataBounds.input_test,
    ``Chain.DataBounds.tilt_frame, ``Chain.DataBounds.pay_step, ``Chain.DataBounds.iterate,
    ``Chain.DataBounds.endpoint_cost, ``Chain.DataBounds.hermitian_moment,
    ``Chain.DataBounds.oriented_moment, ``recover, ``Chain.DataBounds.words, ``WordControl.column,
    ``wick, ``meanK_ibp, ``SymbolLaw.simple, ``moment_step, ``SymbolLaw.depth, ``high_column,
    ``Chain.DataBounds.high, ``choose_order, ``net_price, ``read_compress, ``Panel.paid,
    ``Chain.Choice.pay_all, ``Chain.DataBounds.charges, ``Chain.DataBounds.paid_integral,
    ``Chain.Choice.word_le, ``column_range, ``prefix_estimate, ``log_prefix_estimate,
    ``Chain.Controlled.tilt, ``Chain.Controlled.excess, ``steering, ``Chain.Controlled.record,
    ``record_estimate, ``Chain.finite_reading, ``Chain.general_reading, ``Chain.word_measurable,
    ``Chain.reading_measurable, ``long_moment] do
    Verification.checkTheorem n
