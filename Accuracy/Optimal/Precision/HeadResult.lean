import Accuracy.Optimal.Precision.Endpoints.Read
import Accuracy.Optimal.Precision.Endpoints.Gain

/-! # Both single-transfer terms at the endpoints of the integration by parts -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


open Head

theorem head_price {K : ℕ} [NeZero K] {B : ℝ} (_hB : 1 ≤ B) : HeadPrice K B := by
  intro H hH
  refine ⟨priceTag (fee K B) H, le_add_of_nonneg_right (by positivity), 2, ?_⟩
  intro k q R _ hk hL S hB C a P Q h
  have s : SlotScale q k := ⟨hk,hL⟩
  subst B
  constructor
  · refine Film.mass_le fun w => ?_
    rw [Film.act_at,single_all]
    exact collect s hH h.good 0 1 (fee K S.B) (fit_top h a 1 w)
  · refine Film.mass_le fun w => ?_
    rw [Film.act_at,other_end]
    have ht := collect s hH h.good 1 0 (star (fee K S.B)) (fit_ref h 0 w)
    rw [show priceTag (star (fee K S.B)) H = priceTag (fee K S.B) H by
      rw [priceTag,priceTag,norm_star]] at ht
    exact ht

end QuantumSwitch.Accuracy.Optimal.Precision
