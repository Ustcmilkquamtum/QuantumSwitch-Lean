import QuantumSwitch.Stinespring.Applications.Petz.Reference
import QuantumSwitch.Channels.InverseRoot

/-!
# The support restriction for recovery

All inverses are spectral inverses on the support. We move the inverse
through the auxiliary observable by commutation, so the argument also
applies to singular output states.
-/

namespace QuantumSwitch.Petz

open QIT Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {T H : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

def inverse (ρ : State T) := psdInvSqrt ρ.matrix ρ.pos.isHermitian

def support (ρ : State T) := inverse ρ * ρ.matrix * inverse ρ

theorem support_square (ρ : State T) : support ρ * support ρ = support ρ :=
  psdInvSqrt_support_idempotent ρ.pos

theorem support_mul (ρ : State T) : support ρ * ρ.matrix = ρ.matrix :=
  InverseRoot.support_mul ρ.pos

theorem support_right (ρ : State T) : support ρ = ρ.matrix * (inverse ρ * inverse ρ) := by
  have he : Commute (inverse ρ) ρ.matrix :=
    InverseRoot.commute ρ.pos.isHermitian ρ.matrix (Commute.refl _)
  rw [support, he.eq, Matrix.mul_assoc]

omit [DecidableEq T] in
theorem trace_sandwich (A X Y : CMatrix T) :
    (X * (A * Y * A)).trace = (A * X * A * Y).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem cancel (ρ : State T) (X Y : CMatrix T)
    (hs : support ρ * X = X) (hc : Commute ρ.matrix Y) :
    (ρ.matrix * Y * (inverse ρ * X * inverse ρ)).trace = (Y * X).trace := by
  have he : Commute (inverse ρ) Y := InverseRoot.commute ρ.pos.isHermitian _ hc
  have hi : inverse ρ * (ρ.matrix * Y) * inverse ρ = Y * support ρ := by
    rw [hc.eq, ← Matrix.mul_assoc, he.eq, support]
    simp only [Matrix.mul_assoc]
  rw [trace_sandwich, hi, Matrix.mul_assoc, hs]

variable [Nonempty H]

theorem support_tensor (x : T) (N : Channel T T) (U : ReferenceIsometry H H) :
    support (output x N U) * (support (N.applyState (basis x)) ⊗ₖ (1 : CMatrix H)) =
      support (N.applyState (basis x)) ⊗ₖ (1 : CMatrix H) := by
  let ω := N.applyState (basis x)
  let ρ := output x N U
  have he : ρ.matrix = (Fintype.card H : ℂ)⁻¹ • (ω.matrix ⊗ₖ (1 : CMatrix H)) := by
    rw [output_matrix, State.maximallyMixed_matrix, Matrix.kronecker_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hr : (Fintype.card H : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  have hs : support ρ * (ω.matrix ⊗ₖ (1 : CMatrix H)) = ω.matrix ⊗ₖ (1 : CMatrix H) := by
    apply smul_right_injective _ hr
    dsimp only
    rw [← Matrix.mul_smul, ← he, support_mul]
  have hf : support ω ⊗ₖ (1 : CMatrix H) =
      (ω.matrix ⊗ₖ (1 : CMatrix H)) * ((inverse ω * inverse ω) ⊗ₖ (1 : CMatrix H)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, support_right]
  change support ρ * (support ω ⊗ₖ (1 : CMatrix H)) = support ω ⊗ₖ (1 : CMatrix H)
  rw [hf, ← Matrix.mul_assoc, hs]

def supported (ω : State T) (X : CMatrix (T × H)) : Prop :=
  (support ω ⊗ₖ (1 : CMatrix H)) * X * (support ω ⊗ₖ (1 : CMatrix H)) = X

theorem support_output (x : T) (N : Channel T T) (U : ReferenceIsometry H H)
    {X : CMatrix (T × H)} (hs : supported (N.applyState (basis x)) X) :
    support (output x N U) * X = X := by
  let P := support (N.applyState (basis x)) ⊗ₖ (1 : CMatrix H)
  calc
    _ = support (output x N U) * (P * X * P) := congrArg (_ * ·) (Eq.symm hs)
    _ = P * X * P := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, support_tensor]
    _ = X := hs

theorem commute_output (x : T) (N : Channel T T) (U : ReferenceIsometry H H) (Y : CMatrix H) :
    Commute (output x N U).matrix ((1 : CMatrix T) ⊗ₖ Y) := by
  unfold Commute SemiconjBy
  rw [output_matrix, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, State.maximallyMixed_matrix, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one]

end

end QuantumSwitch.Petz
