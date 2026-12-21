import Accuracy.Optimal.Precision.ARowBound
import Accuracy.Optimal.Precision.VRowBound
import Accuracy.Optimal.Precision.BellReadout

/-! # Physical bounds on the two complete rows at all deterministic cuts -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


theorem directed_rows : DirectedRows := by
  intro A hA
  obtain ⟨D,hD,k₀,h⟩ := section_estimate (show 1 ≤ A by linarith)
  refine ⟨D,hD,k₀,?_⟩
  intro k K q R _ _ hk hl hb S C a z hz hz' hg p I c e hne J
  have hh := S.sees C a hA h hk hl hb hz hz' hg
  exact ⟨S.a_bound C a p I J hh hne,S.v_bound C a p I J hh hne⟩


end QuantumSwitch.Accuracy.Optimal.Precision
