import Accuracy.TwoSidedCorrection.PortSector

/-!
# Joint resolution of the shape and the residual Bell weight

The positive block B is h times the projection on the component indexed
by μ and ν. We first work with B, without dividing by h, so the equalities
also cover the zero-content boundary.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Equiv Young Young.Bell Finset
open scoped Kronecker ComplexOrder

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def eigenvalue (d : ℕ) (μ ν : YoungDiagram) : ℂ :=
  1 + ((total ν - total μ : ℤ) : ℂ) / d

def piece (T : Type) [Fintype T] [DecidableEq T] (s : Fin (n+1)) (μ ν : YoungDiagram) :=
  sector T n ν * insertion T s * schur T n μ

def weight (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (μ ν : YoungDiagram) :=
  sector T n ν * residual T n μ

theorem piece_last (s : Fin (n+1)) (μ ν : YoungDiagram) :
    piece T s μ ν =
      onPorts T (n+1) (order s) * (sector T n ν * lastPort T n * schur T n μ) := by
  rw [piece, insertion, ← Matrix.mul_assoc, (sector_permutes ν _).eq]
  simp only [Matrix.mul_assoc]

theorem piece_zero {μ ν : YoungDiagram} (h : ¬Branch μ ν) (s : Fin (n+1)) :
    piece T s μ ν = 0 := by
  rw [piece_last, sector, lastPort_zero h, Matrix.mul_zero]

theorem piece_eigen [Nonempty T] (s : Fin (n+1)) (μ ν : YoungDiagram) :
    Γ T (n+1) * piece T s μ ν = eigenvalue (Fintype.card T) μ ν • piece T s μ ν := by
  rw [piece_last, ← Matrix.mul_assoc, (Γ_perm _).eq, Matrix.mul_assoc, sector,
    lastPort_eigen, Matrix.mul_smul]
  rfl

theorem weight_sum (μ ν : YoungDiagram) :
    weight T n μ ν = ∑ s : Fin (n+1), piece T s μ ν * (piece T s μ ν)ᴴ := by
  have h : weight T n μ ν = sector T n ν * residual T n μ * sector T n ν := by
    rw [weight, Matrix.mul_assoc, ← sector_residual, ← Matrix.mul_assoc, sector_square]
  rw [h, residual, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have hs (A : Matrix (Words n T) (T × Words (n+1) T) ℂ) :
      schur T n μ * (schur T n μ * A) = schur T n μ * A := by
    rw [← Matrix.mul_assoc, schur_square]
  simp only [piece, conjTranspose_mul, schur_adjoint, sector_adj, Matrix.mul_assoc, hs]

theorem weight_psd (μ ν : YoungDiagram) : (weight T n μ ν).PosSemidef := by
  rw [weight_sum]
  exact posSemidef_sum _ fun s _ => posSemidef_self_mul_conjTranspose _

theorem weight_zero {μ ν : YoungDiagram} (h : ¬Branch μ ν) :
    weight T n μ ν = 0 := by
  simp only [weight_sum, piece_zero h, Matrix.zero_mul, sum_const_zero]

theorem sector_Γ (ν : YoungDiagram) :
    sector T n ν * Γ T (n+1) = Γ T (n+1) * sector T n ν := by
  rw [sector, amplify_schur]
  exact cut_commutes _ _ _ Γ_perm

theorem residual_piece [Nonempty T] (s : Fin (n+1)) (μ ν : YoungDiagram) :
    residual T n μ * piece T s μ ν =
      eigenvalue (Fintype.card T) μ ν • piece T s μ ν := by
  rw [← piece_eigen, piece, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← sector_residual,
    Matrix.mul_assoc _ (residual T n μ), residual_action, Matrix.mul_assoc,
    Matrix.mul_assoc, schur_square, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sector_Γ]
  simp only [Matrix.mul_assoc]

theorem residual_other [Nonempty T] {μ μ' : YoungDiagram} (h : μ ≠ μ')
    (s : Fin (n+1)) (ν : YoungDiagram) :
    residual T n μ * piece T s μ' ν = 0 := by
  rw [piece, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← sector_residual,
    Matrix.mul_assoc _ (residual T n μ), residual_action, Matrix.mul_assoc,
    Matrix.mul_assoc, schur_orthogonal _ _ h, Matrix.mul_zero, Matrix.mul_zero]

theorem sector_piece (s : Fin (n+1)) (μ ν : YoungDiagram) :
    sector T n ν * piece T s μ ν = piece T s μ ν := by
  rw [piece, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sector_square]

theorem sector_other {ν ν' : YoungDiagram} (h : ν ≠ ν') (s : Fin (n+1)) (μ : YoungDiagram) :
    sector T n ν * piece T s μ ν' = 0 := by
  rw [piece, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sector_orthogonal h, Matrix.zero_mul,
    Matrix.zero_mul]

theorem weight_idempotence [Nonempty T] (μ ν : YoungDiagram) :
    weight T n μ ν * weight T n μ ν =
      eigenvalue (Fintype.card T) μ ν • weight T n μ ν := by
  have h (s : Fin (n+1)) : weight T n μ ν * piece T s μ ν =
      eigenvalue (Fintype.card T) μ ν • piece T s μ ν := by
    rw [weight, Matrix.mul_assoc, residual_piece, Matrix.mul_smul, sector_piece]
  conv_lhs => rhs; rw [weight_sum]
  conv_rhs => rhs; rw [weight_sum]
  rw [Matrix.mul_sum, Finset.smul_sum]
  exact sum_congr rfl fun s _ => by rw [← Matrix.mul_assoc, h, Matrix.smul_mul]

theorem weight_orthogonal [Nonempty T] {μ ν μ' ν' : YoungDiagram} (h : μ ≠ μ' ∨ ν ≠ ν') :
    weight T n μ ν * weight T n μ' ν' = 0 := by
  have h₀ (s : Fin (n+1)) : weight T n μ ν * piece T s μ' ν' = 0 := by
    rcases h with h|h
    · rw [weight, Matrix.mul_assoc, residual_other h, Matrix.mul_zero]
    · rw [weight, sector_residual, Matrix.mul_assoc, sector_other h, Matrix.mul_zero]
  rw [weight_sum μ' ν', Matrix.mul_sum]
  exact sum_eq_zero fun s _ => by rw [← Matrix.mul_assoc, h₀, Matrix.zero_mul]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
