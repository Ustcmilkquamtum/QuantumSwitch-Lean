import Accuracy.Lower.Frame.Types

/-!
# Common types for the adaptive calibration

All projections and transfer matrices are in the private coordinates.
The product estimate quantifies over four independent unit directions.
-/

open Matrix QIT
open scoped Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower

variable {k K : ℕ}

def pairVector (x y : Fin k → ℂ) : Frame.Pair k → ℂ := fun p => x p.1 * y p.2

def ProductBound (M : CMatrix (Frame.Pair k)) (r : ℝ) : Prop :=
  ∀ x y u v : Fin k → ℂ, weight x = 1 → weight y = 1 → weight u = 1 → weight v = 1 →
    ‖overlap (pairVector x y) (M *ᵥ pairVector u v)‖ ≤ r

structure FactorCut (P : CMatrix (Fin k)) (c : ℝ) : Prop where
  adjoint : Pᴴ = P
  square : P * P = P
  loss : ((1 - P).rank : ℝ) ≤ c * (k : ℝ)

def orientationError (O : Fin K → Haar.Frame (Frame.Pair k))
    (P Q : Fin K → CMatrix (Fin k)) (C : Fin K → CMatrix (Frame.Pair k)) (t : Fin K → ℂ)
    (a d : Fin K) : CMatrix (Frame.Pair k) :=
  C a * (O d).valᴴ - if a = d then t a • (P a ⊗ₖ Q a) else 0

structure Calibrated (O : Fin K → Haar.Frame (Frame.Pair k))
    (P Q : Fin K → CMatrix (Fin k)) (C : Fin K → CMatrix (Frame.Pair k))
    (t : Fin K → ℂ) (B : ℝ) : Prop where
  range : ∀ a, (P a ⊗ₖ Q a) * C a = C a
  exact_sum : ∑ a, (O a).valᴴ * C a = (K : ℂ) • (1 : CMatrix (Frame.Pair k))
  bounded : ∀ a, ‖C a‖ ≤ B
  scalar : ∀ a, ‖t a‖ ≤ B
  product : ∀ a d, ProductBound (orientationError O P Q C t a d) (B / Real.sqrt k)

def CalibrationCode [NeZero K] (O : Fin K → Haar.Frame (Frame.Pair k)) (c B : ℝ) : Prop :=
  O 0 = 1 ∧ ∀ P Q : Fin K → CMatrix (Fin k),
    (∀ a, FactorCut (P a) c) → (∀ a, FactorCut (Q a) c) →
      ∃ C t, Calibrated O P Q C t B

end QuantumSwitch.Accuracy.Optimal.Shared
