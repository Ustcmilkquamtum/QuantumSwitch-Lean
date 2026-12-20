import Accuracy.TwoSidedCorrection.OrderedPort

/-!
# Resolving the Bell sum by the shape of the remaining registers

Each off-diagonal Gram block is a scalar times a residual permutation.
Consequently the residual Schur projector can be moved through every
Gram block, even though the two vacant positions can be different.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Equiv Young Young.Bell Finset
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem insertion_cross [Nonempty T] {s t : Fin (n+1)} (hst : s ≠ t) :
    ∃ p : Perm (Fin n), (insertion T s)ᴴ * insertion T t =
      (Fintype.card T : ℂ)⁻¹ • wires T n p := by
  obtain ⟨p,hp⟩ := insertion_perm (T := T) (swap s t) t
  rw [swap_apply_right] at hp
  have ht : J T t * ((J T t)ᴴ * insertion T t) = insertion T t := by
    rw [← Matrix.mul_assoc, ← insertion_output, Matrix.mul_assoc, insertion_iso, Matrix.mul_one]
  have hst' := other_port (T := T) hst
  change J T s * ((J T s)ᴴ * J T t) = (Fintype.card T : ℂ)⁻¹ •
    (onPorts T (n+1) (swap s t) * J T t) at hst'
  have h := congrArg (fun X => X * ((J T t)ᴴ * insertion T t)) hst'

  rw [Matrix.smul_mul, Matrix.mul_assoc (onPorts T (n+1) (swap s t)), ht, hp,
    ← Matrix.mul_assoc (J T s), Matrix.mul_assoc, ht, ← insertion_output,
    Matrix.mul_assoc] at h
  refine ⟨p, ?_⟩
  have h' := congrArg (fun X => (insertion T s)ᴴ * X) h

  rwa [← Matrix.mul_assoc, insertion_iso, Matrix.one_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, insertion_iso, Matrix.one_mul] at h'

theorem gram_commutes [Nonempty T] (μ : YoungDiagram) (s t : Fin (n+1)) :
    schur T n μ * ((insertion T s)ᴴ * insertion T t) =
      (insertion T s)ᴴ * insertion T t * schur T n μ := by
  by_cases h : s = t
  · rw [h, insertion_iso, Matrix.mul_one, Matrix.one_mul]
  obtain ⟨p,hp⟩ := insertion_cross (T := T) h
  rw [hp, Matrix.mul_smul, Matrix.smul_mul, (schur_perm T n μ p).eq]

def residual (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (μ : YoungDiagram) :=
  ∑ s : Fin (n+1), insertion T s * schur T n μ * (insertion T s)ᴴ

theorem residual_adj (μ : YoungDiagram) : (residual T n μ)ᴴ = residual T n μ := by
  simp only [residual, Matrix.conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    schur_adjoint, Matrix.mul_assoc]

theorem residual_action [Nonempty T] (μ : YoungDiagram) (t : Fin (n+1)) :
    residual T n μ * insertion T t = Γ T (n+1) * insertion T t * schur T n μ := by
  rw [residual, ← insertion_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, gram_commutes]
  simp only [Matrix.mul_assoc]

theorem residual_perm (μ : YoungDiagram) (g : Perm (Fin (n+1))) :
    Commute (residual T n μ) (onPorts T (n+1) g) := by
  have h : onPorts T (n+1) g * residual T n μ * onPorts T (n+1) g⁻¹ =
      residual T n μ := by
    rw [residual, Matrix.mul_sum, Matrix.sum_mul]
    apply Fintype.sum_equiv g
    intro s
    obtain ⟨p,hp⟩ := insertion_perm (T := T) g s
    rw [← onPorts_unitary T (n+1) g, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (insertion T s)ᴴ, ← conjTranspose_mul, hp,
      conjTranspose_mul, wires_unitary, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (wires T n p), ← (schur_perm T n μ p).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (wires T n p), ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]
  have h' := congrArg (fun A => A * onPorts T (n+1) g) h
  rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one] at h'
  exact h'.symm

def sector (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (ν : YoungDiagram) :=
  (1 : Matrix T T ℂ) ⊗ₖ schur T (n+1) ν

theorem sector_residual (μ ν : YoungDiagram) :
    sector T n ν * residual T n μ = residual T n μ * sector T n ν := by
  rw [sector, amplify_schur]
  exact cut_commutes _ _ _ (residual_perm μ)

theorem sector_permutes (ν : YoungDiagram) (g : Perm (Fin (n+1))) :
    Commute (sector T n ν) (onPorts T (n+1) g) := by
  rw [sector, amplify_schur]
  exact sector_perm _ _ _

theorem sector_adj (ν : YoungDiagram) : (sector T n ν)ᴴ = sector T n ν := by
  rw [sector, conjTranspose_kronecker, conjTranspose_one, schur_adjoint]

theorem sector_square (ν : YoungDiagram) : sector T n ν * sector T n ν = sector T n ν := by
  rw [sector, ← Matrix.mul_kronecker_mul, Matrix.one_mul, schur_square]

theorem sector_orthogonal {ν ν' : YoungDiagram} (h : ν ≠ ν') :
    sector T n ν * sector T n ν' = 0 := by
  rw [sector, sector, ← Matrix.mul_kronecker_mul, schur_orthogonal T _ h, Matrix.kronecker_zero]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
