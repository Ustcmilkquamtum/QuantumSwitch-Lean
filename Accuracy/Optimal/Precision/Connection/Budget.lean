import Accuracy.Optimal.Precision.LinkRows

/-! # The link price fits the directed-row scale without any tail assumption -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared World Film
namespace Connection

variable {k K q R : ℕ}

def allowance (A F : ℝ) := 1 + F^2*A

theorem budget (s : SlotScale q k) {A : ℝ} (hA : 1 ≤ A) (F : ℝ) (I : Finset (Fin q)) :
    (I.card:ℝ) * (F^2/k * (I.card * (A * (q * price q k / k)^2))) ≤
      allowance A F * (k:ℝ)^2 * load q k^2 := by
  have hi : (I.card:ℝ) ≤ q := by exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin _)
  have hk := s.pos
  have hL := s.pos_load
  calc
    _ ≤ (q:ℝ) * (F^2/k * (q * (A * (q * price q k / k)^2))) := by gcongr
    _ = F^2*A/16 * (k:ℝ)^2 * k := by
      rw [price,s.amount]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul _ s.key (by positivity) (by unfold allowance; positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold allowance
      linarith only [show 0 ≤ F^2*A by positivity]


end Connection

end QuantumSwitch.Accuracy.Optimal.Precision
