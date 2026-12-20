import QuantumSwitch.Stinespring.Port.PGM
import QuantumSwitch.Stinespring.Port.Choi

/-!
# Reduction to one compressed Bell operator

For a permutation-invariant resource that respects the Bell measurement
support, the fidelity trace is the same at every port. The kernel
completion contributes exactly zero.
-/

namespace QuantumSwitch.Port

open QIT Matrix Young Young.Bell
open scoped Kronecker

noncomputable section

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def compressed (r : Fin n) (B : CMatrix (Sender T n)) : CMatrix (Rest T r) :=
  (J T r)ᴴ * B * J T r

theorem compressed_effect (C : CMatrix (Words n T)) (hc : Commute (Γ T n) (lift C))
    (r : Fin n) :
    compressed r (weighted C (effect T n r)) =
      (compressed r (inverse T n * lift C))ᴴ * compressed r (inverse T n * lift C) := by
  have hz : kernel T n * (lift C * J T r) = 0 := by
    rw [← Matrix.mul_assoc, (kernel_commute hc).eq, Matrix.mul_assoc,
      kernel_insert, Matrix.mul_zero]
  simp only [compressed, weighted, effect, Matrix.conjTranspose_mul, inverse_adjoint,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul,
    hz, smul_zero, add_zero]

theorem compressed_permute (B : CMatrix (Sender T n))
    (g : Equiv.Perm (Fin n)) (hc : Commute B (onPorts T n g)) (r : Fin n)
    (u v : Rest T r) :
    compressed (g r) B (relabel T g r u) (relabel T g r v) = compressed r B u v := by
  let U := onPorts T n g
  have hu : Uᴴ * U = 1 := by
    rw [show Uᴴ = onPorts T n g⁻¹ from onPorts_unitary T n g, show U = onPorts T n g from rfl,
      ← map_mul, inv_mul_cancel, map_one]
  have h : (U * J T r)ᴴ * B * (U * J T r) = compressed r B := by
    rw [Matrix.conjTranspose_mul, compressed]
    have e : Uᴴ * (B * U) = B := by
      rw [show B * U = U * B from hc.eq, ← Matrix.mul_assoc, hu, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B U, ← Matrix.mul_assoc Uᴴ, e]
  have hrel : U * J T r = (J T (g r)).submatrix id (relabel T g r) := by
    ext p w
    exact onPorts_J g r p w
  rw [← h, compressed, hrel]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]

theorem compressed_trace_permute (B : CMatrix (Sender T n))
    (hc : ∀ g, Commute B (onPorts T n g)) (r s : Fin n) :
    ((compressed r B)ᴴ * compressed r B).trace =
      ((compressed s B)ᴴ * compressed s B).trace := by
  have he (g : Equiv.Perm (Fin n)) :
      ((compressed r B)ᴴ * compressed r B).trace =
        ((compressed (g r) B)ᴴ * compressed (g r) B).trace := by
    rw [Matrix.trace, Matrix.trace]
    refine Fintype.sum_equiv (relabel T g r) _ _ fun u => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (relabel T g r) _ _ fun v => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      compressed_permute B g (hc g)]
  let f := fun i : Fin n => ((compressed i B)ᴴ * compressed i B).trace
  exact (he (Equiv.swap r s)).trans (congrArg f (Equiv.swap_apply_left r s))

theorem lift_permutation (C : CMatrix (Words n T)) (g : Equiv.Perm (Fin n))
    (hc : Commute C (wires T n g)) : Commute (lift C) (onPorts T n g) := by
  change ((1 : CMatrix T) ⊗ₖ C) * ((1 : CMatrix T) ⊗ₖ wires T n g) =
    ((1 : CMatrix T) ⊗ₖ wires T n g) * ((1 : CMatrix T) ⊗ₖ C)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hc.eq]

theorem sum_compressed (C : CMatrix (Words n T))
    (hc : Commute (Γ T n) (lift C)) (hp : ∀ g, Commute C (wires T n g)) (s : Fin n) :
    (∑ r, ((J T r)ᴴ * weighted C (effect T n r) * J T r).trace) =
      (n : ℂ) * ((compressed s (inverse T n * lift C))ᴴ *
        compressed s (inverse T n * lift C)).trace := by
  have h (g : Equiv.Perm (Fin n)) : Commute (inverse T n * lift C) (onPorts T n g) :=
    (inverse_commute (Γ_perm g)).mul_left (lift_permutation C g (hp g))
  have e (r : Fin n) := congrArg Matrix.trace (compressed_effect C hc r)
  change (∑ r, (compressed r (weighted C (effect T n r))).trace) = _
  simp_rw [e, fun r => compressed_trace_permute _ h r s]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end QuantumSwitch.Port
