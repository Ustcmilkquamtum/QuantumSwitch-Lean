import Accuracy.Optimal.Precision.BeforeA.Test
import Accuracy.Optimal.Precision.BeforeA.Scalar

/-! # A free derivative to the left of a single A emission -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


open FirstMark

theorem front_a_price (K : ℕ) [NeZero K] {B : ℝ} (_hB : 1 ≤ B) : FrontAPrice K B := by
  intro H hH
  refine ⟨amount ‖fee K B‖ H (tagCost K),amount_one hH (tagCost_one K),2,?_⟩
  intro k q R _ _ S hB h C a P Q V W g t
  subst B
  refine ⟨fun p F c e hc s l => FirstMark.last S C a F c e p hc s l,
    fun p F c e hc s l => FirstMark.rare S C a F c e p hc s l h t, ?_⟩
  intro p F c e hc
  exact (FirstMark.total S C a F c e p hc hH h g).trans
    (FirstMark.scalar hH (tagCost_one K) h.size)

end QuantumSwitch.Accuracy.Optimal.Precision
