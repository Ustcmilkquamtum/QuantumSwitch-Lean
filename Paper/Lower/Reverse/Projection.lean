import Accuracy.Lower.Frame.Euclidean

/-!
# Projection estimates for subnormalized vectors
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

variable {X : Type} [Fintype X]

structure Projector (P : Module.End ℂ (X → ℂ)) : Prop where
  adjoint : ∀ u v, overlap u (P v) = overlap (P u) v
  square : ∀ v, P (P v) = P v

namespace Projector

variable {P Q : Module.End ℂ (X → ℂ)} (h : Projector P)

include h

theorem expectation (v : X → ℂ) : overlap v (P v) = (weight (P v) : ℂ) := by
  rw [← overlap_self, ← h.adjoint, h.square]

theorem losses (v : X → ℂ) : weight (P v) + weight (v - P v) = weight v := by
  have hz : overlap (P v) (v - P v) = 0 := by
    rw [← h.adjoint, map_sub, h.square, sub_self, overlap_zero_right]
  rw [← weight_add_orthogonal hz, add_comm, sub_add_cancel]

theorem bound (v : X → ℂ) : weight (P v) ≤ weight v :=
  (le_add_of_nonneg_right (weight_nonneg _)).trans_eq (h.losses v)

theorem transfer (k : Projector Q) {r : ℝ}
    (hPQ : ∀ v, P (Q (P v)) = (r : ℂ) • P v)
    {v : X → ℂ} (hv : P v = v) :
    weight (Q v) = r * weight v := by
  apply Complex.ofReal_injective
  have he := hPQ v
  rw [hv] at he
  rw [← k.expectation, Complex.ofReal_mul, ← overlap_self, ← overlap_smul_right,
    ← he, h.adjoint, hv]

end Projector

end

end QuantumSwitch.Paper.Lower.Reverse
