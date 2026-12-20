import Accuracy.Erasure.Late
import Verification.Audit

/-! # A.S2.1 on rectangular channels and arbitrary purified interleavings -/

open Matrix QIT QuantumSwitch
open QuantumSwitch.Accuracy QuantumSwitch.Accuracy.Cut QuantumSwitch.Accuracy.Score
open QuantumSwitch.Accuracy.Erasure
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

example {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T X Y : Register}
    {n : ℕ} (V : ReferenceIsometry I T) (e : T)
    (c : Procedure I T X Y n) (P : Matrix X I ℂ) (U : ReferenceIsometry I Y)
    {c₀ ε : ℝ} (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ mass P) (hw' : mass P ≤ 1)
    (hε : 0 < ε) (he : ε ≤ threshold c₀)
    (h : ∀ K : CMatrix I, IsUnit K → (1 - Kᴴ * K).PosDef →
      1 - Kᴴ * K ≤ (1/4 : ℝ) • (1 : CMatrix I) →
      let E := 1 - Kᴴ * K
      let N := c.blocks V e P K (CFC.sqrt E)
      (∑ j, traceNorm (decouple (hidden (N j)))) ≤ c₀ * Real.sqrt ε ∧
      (∑ j, mass (applyOut (Code.perp U) (N j))) ≤ E.trace.re / Fintype.card I + c₀ * ε ∧
      (∑ j, mass (applyOut U.matrixᴴ (N j) -
          projection K (applyOut U.matrixᴴ (N j)))) ≤ c₀ * ε) :
    rate c₀ * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) :=
  c.lower V e P U hk hw hw' hε he h

run_cmd do
  for n in [``W_success, ``W_erasure, ``ops_gram, ``W_isometry, ``W_bell, ``sqrt_complete,
      ``stack_iso, ``purification_trace, ``purification_run, ``purification_count,
      ``records_degree, ``records_poly, ``records_trace, ``records_weight, ``records_count,
      ``Erasure.strict, ``physical_tests, ``physical_lower, ``Procedure.prepare_iso,
      ``Procedure.history_eq, ``Procedure.records_eq, ``Procedure.lower, ``Erasure.score,
      ``Erasure.delayed, ``Erasure.late] do
    Verification.checkTheorem n
