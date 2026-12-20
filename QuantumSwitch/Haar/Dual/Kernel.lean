import QuantumSwitch.Haar.Dual.Transpose
import QuantumSwitch.Stinespring.Port.PGM

/-!
# The trace-free summand of the conjugate tensor action

Q is the orthogonal projector onto the common kernel of all Bell
contractions. Inserting a distinguished conjugate letter yields exactly
this extra summand besides the ordinary polynomial summands.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

abbrev Q (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) := Port.kernel T n

theorem Q_star : (Q T n)ᴴ = Q T n := (Port.kernel_nonneg _ _).isHermitian.eq

theorem Q_insert (i : Fin n) : Q T n * J T i = 0 := Port.kernel_insert i

theorem insert_Q (i : Fin n) : (J T i)ᴴ * Q T n = 0 := by
  simpa only [Matrix.conjTranspose_mul, Q_star, Matrix.conjTranspose_zero]
    using congrArg Matrix.conjTranspose (Q_insert (T := T) i)

theorem Q_comp : 1 - Q T n = Γ T n * (Port.inverse T n * Port.inverse T n) := by
  have hc : Commute (Port.inverse T n) (Γ T n) := Port.inverse_commute (Commute.refl _)
  rw [Q, Port.kernel, sub_sub_cancel, hc.eq, Matrix.mul_assoc]

theorem Q_idem : Q T n * Q T n = Q T n := by
  have h : Q T n * (1 - Q T n) = 0 := by
    rw [Q_comp, ← Matrix.mul_assoc, show Q T n * Γ T n = 0 from Port.kernel_mul _ _,
      Matrix.zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
  exact h.symm

theorem Q_perm (g : Perm (Fin n)) : Commute (Q T n) (amp T (wires T n g)) :=
  Port.kernel_commute (Γ_perm g)

theorem Q_schur (μ : YoungDiagram) : Commute (Q T n) (amp T (schur T n μ)) := by
  change Commute (Q T n) ((1 : CMatrix T) ⊗ₖ schur T n μ)
  rw [amplify_schur]
  exact (cut_commutes _ _ _ Q_perm).symm

theorem Q_moved [Nonempty T] (i : Fin n) (g : Perm (Fin n)) :
    Q T n * flip (leg (wires T (n+1) (cosets n (i.castSucc,g)))) = 0 := by
  rw [cosets_leg, flip_right, flip_shift, ← Matrix.mul_assoc, Matrix.mul_smul,
    ← Matrix.mul_assoc, Q_insert, Matrix.zero_mul, smul_zero, Matrix.zero_mul]

theorem moved_Q [Nonempty T] (i : Fin n) (g : Perm (Fin n)) :
    flip (leg (wires T (n+1) (cosets n (i.castSucc,g)))) * Q T n = 0 := by
  rw [cosets_leg, flip_right, flip_shift, Matrix.mul_assoc, ← (Q_perm g).eq,
    ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, insert_Q, Matrix.mul_zero,
    smul_zero, Matrix.zero_mul]

theorem flip_fixed (g : Perm (Fin n)) :
    flip (leg (wires T (n+1) (cosets n (Fin.last n,g)))) = amp T (wires T n g) := by
  rw [cosets_leg, shift_last, map_one, map_one, Matrix.one_mul, flip_amp]

theorem Q_flip [Nonempty T] (g : Perm (Fin (n+1))) :
    Commute (Q T n) (flip (leg (wires T (n+1) g))) := by
  obtain ⟨⟨r,g⟩,rfl⟩ := (cosets n).surjective g
  induction r using Fin.lastCases with
  | last => rw [flip_fixed]; exact Q_perm _
  | cast i => exact (Q_moved i g).trans (moved_Q i g).symm

end QuantumSwitch.Haar.Dual
