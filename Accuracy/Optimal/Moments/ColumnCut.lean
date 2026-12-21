import Accuracy.Optimal.Moments.Targets
import Accuracy.Optimal.Moments.Column

/-!
# First-row truncation for a common source and a free target

The truncation is made only on the tape. It must work simultaneously
for every matrix symbol and every choice of direction.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame
open scoped Kronecker Matrix.Norms.L2Operator

variable {k q : ℕ}

/-- The uncompressed transfer at a fixed matrix outcome. -/
def symbol (q : ℕ) (c e : Bit) (v : Fin k → ℂ) (Z : CMatrix (Fin k)) (x : Fin k) :
    CMatrix (Tape k q) :=
  ∑ i, ∑ j, Z i j • collectiveOp q (mark c e x v i j)

/-- Every scalar index in this interpolation is a target coordinate. -/
def Interpolates (R : CMatrix (Tape k q)) (B : ℝ) : Prop :=
  ∀ (c e : Bit), c ≠ e → ∀ (v : Fin k → ℂ), weight v = 1 →
    ∀ (Z : CMatrix (Fin k)) (m : ℕ), m ≤ k → ∀ (r : ℝ), 0 < r →
    ∀ ξ : Tape k q → ℂ,
      Column.mass (symbol q c e v Z) 1 (R *ᵥ ξ) ≤
        (r + m * (B*k*load q k*‖Z‖^2)) * weight (R *ᵥ ξ) +
          Column.mass (symbol q c e v Z) (m+1) (R *ᵥ ξ) / r^m

def TapeCut : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → 1 ≤ load q k →
      ∀ (P : Chain k q), P.Controlled A →
      ∃ R : CMatrix (Tape k q), Rᴴ = R ∧ R * R = R ∧ Interpolates R B ∧
        ∀ V : Basis k, weight (((1-R) ⊗ₖ (1 : CMatrix P.Last)) *ᵥ P.run V)
          ≤ Real.exp (-(k*load q k))

end QuantumSwitch.Accuracy.Optimal.Moments
