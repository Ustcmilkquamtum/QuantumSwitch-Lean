import Accuracy.TwoSidedCorrection.LateError
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Moving an untouched program bra through a rotation

The intertwiner may be rectangular. The identity is proved directly for
the two norm-convergent exponential series, so no unitary extension to a
larger Hilbert space is required.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β σ r : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq r]

theorem exp_intertwines {E : Matrix β α ℂ} {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (h : E * A = B * E) :
    E * NormedSpace.exp A = NormedSpace.exp B * E := by
  have hp (n : ℕ) : E * A ^ n = B ^ n * E := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_succ]
  let L := mulLeftLinearMap α ℂ E
  let R := mulRightLinearMap β ℂ E
  have hL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map L L.continuous_of_finiteDimensional
  have hR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map R R.continuous_of_finiteDimensional
  refine hL.tsum_eq.symm.trans (Eq.trans ?_ hR.tsum_eq)
  exact tsum_congr fun n => by simp [L, R, hp]

omit [DecidableEq α] [DecidableEq β] in
theorem generators_intertwine {E : Matrix β α ℂ}
    {A p : Matrix α α ℂ} {B q : Matrix β β ℂ}
    (h : E * A = B * E) (g : E * p = q * E) :
    E * (generator A p + secondGenerator A p) = (generator B q + secondGenerator B q) * E := by
  have ha (X : Matrix α α ℂ) : E * (A * X) = B * (E * X) := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have gp (X : Matrix α α ℂ) : E * (p * X) = q * (E * X) := by
    rw [← Matrix.mul_assoc, g, Matrix.mul_assoc]
  simp only [generator, secondGenerator, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc, h, g, ha, gp]

namespace Auxiliary

theorem rotation_natural (H : Blocks ι σ) (e : Matrix β α ℂ)
    {p : Matrix (ι × α) (ι × α) ℂ} {q : Matrix (ι × β) (ι × β) ℂ}
    (hp : spectator ι e * p = q * spectator ι e) :
    withPorts σ r (spectator ι e) * rotation H r p =
      rotation H r q * withPorts σ r (spectator ι e) := by
  apply exp_intertwines
  apply generators_intertwine (correction_spectator H e).symm
  rw [withPorts_mul, withPorts_mul, hp]

theorem rotation_norm {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ}
    (m : ResourceMoments χ H h μ) {p : Matrix (ι × α) (ι × α) ℂ} (hp : pᴴ = p) :
    ‖rotation H r p‖ ≤ 1 := by
  have h₀ : (withPorts σ r p)ᴴ = withPorts σ r p := by rw [withPorts_adjoint, hp]
  exact opNorm_le_one_of_isometry (rotation_unitary _ _ m.hermitian h₀).1

end Auxiliary

end

end QuantumSwitch.Accuracy.TwoSided
