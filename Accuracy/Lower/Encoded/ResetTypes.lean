import Accuracy.Lower.Rare.Types
import QuantumSwitch.Channels.CodeSwitch

/-! # Common preliminary reset and the controlled code subspace -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped Kronecker

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

def reset (V : ReferenceIsometry a b) (σ : State a) (A : Channel a a) :=
  (QuantumSwitch.Code.encode V).comp (A.comp (QuantumSwitch.Code.decode V σ))

def controlledIso (V : ReferenceIsometry a b) : ReferenceIsometry (Bit × a) (Bit × b) where
  matrix := (1 : CMatrix Bit) ⊗ₖ V.matrix
  isometry := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,
      Matrix.one_mul,V.isometry,Matrix.one_kronecker_one]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
