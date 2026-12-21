import Accuracy.Optimal.Precision.UniformRows
import Verification.Audit

/-! # Two physical rows and one direction readout for arbitrary subsets -/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Moments Optimal.Precision
open Transcript World PhysicalPlan
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768

example :
    ∀ A : ℝ, 4 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k K q R : ℕ} [NeZero k] [NeZero K], k₀ ≤ k → Real.sqrt k ≤ load q k →
      Fintype.card (Key K) * (6 * (R : ℝ)) ≤ A*k*load q k →
      ∀ (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K),
      ∀ z : ℝ, 0 ≤ z → z ≤ 1/Real.sqrt (k*load q k) → Bound (z^2) (metric S.G) →
      ∀ (p : Trial K) (I : Finset (Fin q)) (c e : Bit), c ≠ e →
      ∀ J : Readout k (S.Rest C a),
        (∑ x, ∑ m, S.directed C a J (fun y => S.aRow C a p I c e (x,y) m)) ≤
          (‖fee K S.B‖^2 * B)*(k:ℝ)^3*load q k ∧
        (∑ x, S.directed C a J (fun y => S.vRow C a p I c e (x,y))) ≤
          (‖fee K S.B‖^2 * B)*(k:ℝ)^2*load q k^2 :=
  directed_rows

example {k K q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (b : Bit) (T : Finset (Fin q)) :
    ∃ J : Readout k (S.Rest C a), ∀ {I : Type} [Fintype I]
      (v : I → Fin k → Film k K (S.Evidence C a)),
      (∑ t ∈ T, ∑ i, ∑ y, ∑ z,
        ((v i y).duet (Film.act (S.Bline C a b t y z) (v i z))).re) ≤
          ((k:ℝ)^2+T.card) * ∑ i, S.directed C a J (v i) :=
  S.direction_bound C a b T

run_cmd do
  for n in [``Parity.paint_gram, ``Parity.paint_bound, ``Parity.isometric, ``Parity.good,
    ``Parity.controlled, ``Parity.run, ``Parity.section_entry, ``Parity.section_vector,
    ``Parity.mean_le, ``Readout.subBlock_le, ``Readout.subBill_le, ``Readout.subWord_le,
    ``Readout.subBlock_pre, ``Readout.subWord_pre, ``section_estimate, ``SectionEstimate.watched,
    ``Setting.regroup_bound, ``Setting.allField_regular, ``Setting.field_eq, ``Setting.field_deriv,
    ``Setting.takeOut_measure, ``Setting.takeOut_mark, ``Setting.takeOut_sum, ``Setting.a_bound,
    ``Setting.v_bound, ``directed_rows, ``Blank.site_le, ``Blank.measure, ``Setting.bill_mass,
    ``Setting.direction_bound, ``Setting.directed_bell, ``uniform_rows, ``large_setting] do
    Verification.checkTheorem n
