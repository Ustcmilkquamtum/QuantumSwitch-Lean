import Accuracy.Allocation.Test.Residual
import Accuracy.Allocation.Test.Transfer
import Accuracy.Allocation.Test.Ideal
import Accuracy.Allocation.Physical.Positive
import Accuracy.Allocation.Tests

/-!
# The full family of tests for the query-allocation theorem

Each estimate follows from a simulator and its Kraus expansion. The error in
the response combines the endpoint estimate with two changes of vectors.
The transpose and the factor p/k² are consequences of the private Gram
identity. No constants in this file depend on k or the history registers.
-/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

variable [Nonempty I]

theorem response_estimate (hs : c.Simulates ε) (hQ : Realizes c A Q)
    (hpos : PositiveSelection c A hN) (hε : 0 < ε) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z))
    (hΓ : (L Z)ᴴ * L Z = Γ Z) (hp : 0 ≤ p) :
    traceNorm (Allocation.response C Q - ((p:ℂ) / Fintype.card (Pair I)) • Zᵀ) ≤
      88 * (N:ℝ)^2 * ε + 16 * N * Real.sqrt ε := by
  have hd := retained_response hs hQ hpos hε C hA
  have ht := transfer_response hs (subrealizes hQ) hpos C hA hε.le
  rw [← ideal_formula C hp hΓ,← sub_add_sub_cancel (Allocation.response C Q) (withDirect C Q)
    (withIdeal C p Z)]
  refine (traceNorm_add_le _ _).trans ?_
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  linarith [mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) hε.le]

theorem tests (hs : c.Simulates ε) (hQ : Realizes c A Q)
    (hN : 0 < N) (C : Layout I T) (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z))
    (hΓ : (L Z)ᴴ * L Z = Γ Z) (hp : 0 ≤ p) (_hp' : p ≤ 1/4)
    (hε : 0 < ε) (he : (N:ℝ)*ε ≤ 1) :
    Tests C Q Z N p ε 65536 := by
  have hpos := positive_selection c A hN
  have hu : Subrealizes c A Q := subrealizes hQ
  have h₀ : 0 ≤ (N:ℝ)*ε := by positivity
  constructor
  · exact fun d => (data_estimate hs hu hpos he C hA d).trans (by norm_num)
  · exact fun b d => (residual hs hu hpos C hA hε.le hp b d).trans (by linarith)
  · exact fun d => (open_estimate hs hu hpos C hA d).trans (by linarith)
  · exact fun d => (outside_estimate hs hu hpos C hA d).trans (by linarith)
  · exact (replace_estimate hs hu hpos C hA).trans (by linarith)
  · refine (response_estimate hs hQ hpos hε C hA hΓ hp).trans ?_
    linarith [show 0 ≤ (N:ℝ)^2*ε by positivity,show 0 ≤ (N:ℝ)*Real.sqrt ε by positivity]

end QuantumSwitch.Accuracy.Allocation.Test
