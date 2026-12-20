import QuantumSwitch.Young.Bell.Gram

/-! # The joint projections for the full and occupied port diagrams -/

open Equiv QIT Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Young.Bell

variable (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)

def occupiedPart (μ : YoungDiagram) : CMatrix (Domain T n) :=
  (1 : CMatrix (Fin (n+1))) ⊗ₖ schur T n μ

def edge (μ ν : YoungDiagram) : CMatrix (Domain T n) :=
  sector (action_unitary T n) ν * occupiedPart T n μ

variable {n T} {μ ν : YoungDiagram}

theorem occupied_perm (μ : YoungDiagram) (g : Perm (Fin (n+1))) :
    Commute (occupiedPart T n μ) (action T n g) :=
  induced_commute (schur_perm T n μ) g

theorem edge_perm (μ ν : YoungDiagram) (g : Perm (Fin (n+1))) :
    Commute (edge T n μ ν) (action T n g) :=
  (sector_perm _ _ _).mul_left (occupied_perm _ _)

theorem occupied_commutes (μ ν : YoungDiagram) :
    Commute (sector (action_unitary T n) ν) (occupiedPart T n μ) :=
  cut_commutes _ _ _ (occupied_perm μ)

theorem occupied_adjoint (μ : YoungDiagram) :
    (occupiedPart T n μ)ᴴ = occupiedPart T n μ := by
  rw [occupiedPart,conjTranspose_kronecker,conjTranspose_one,schur_adjoint]

theorem occupied_square (μ : YoungDiagram) :
    occupiedPart T n μ * occupiedPart T n μ = occupiedPart T n μ := by
  rw [occupiedPart,← mul_kronecker_mul,Matrix.one_mul,schur_square]

theorem occupied_orthogonal (h : μ ≠ ν) :
    occupiedPart T n μ * occupiedPart T n ν = 0 := by
  rw [occupiedPart,occupiedPart,← mul_kronecker_mul,schur_orthogonal _ _ h,kronecker_zero]

theorem occupied_sum : ∑ μ ∈ shapes n, occupiedPart T n μ = 1 := by
  apply ext_embed
  intro r
  rw [Matrix.sum_mul,Matrix.one_mul]
  simp only [occupiedPart,amplify_embed,← Matrix.mul_sum,schur_sum,Matrix.mul_one]

theorem edge_adjoint (μ ν : YoungDiagram) : (edge T n μ ν)ᴴ = edge T n μ ν := by
  rw [edge,conjTranspose_mul,occupied_adjoint,sector_adjoint,(occupied_commutes _ _).eq]

theorem edge_square (μ ν : YoungDiagram) : edge T n μ ν * edge T n μ ν = edge T n μ ν := by
  rw [edge, Matrix.mul_assoc, ← Matrix.mul_assoc (occupiedPart T n μ),
    ← (occupied_commutes _ _).eq, Matrix.mul_assoc (sector _ _),occupied_square,
    ← Matrix.mul_assoc,sector_square]

theorem edge_nonneg (μ ν : YoungDiagram) : 0 ≤ edge T n μ ν := by
  have h := (posSemidef_conjTranspose_mul_self (edge T n μ ν)).nonneg
  rwa [edge_adjoint,edge_square] at h

theorem edge_sum (μ : YoungDiagram) :
    ∑ ν ∈ shapes (n+1), edge T n μ ν = occupiedPart T n μ := by
  simp only [edge, ← Matrix.sum_mul,sector_sum,Matrix.one_mul]

theorem edge_last (μ ν : YoungDiagram) :
    edge T n μ ν * embed (Words n T) (Fin.last n) =
    sector (action_unitary T n) ν * embed (Words n T) (Fin.last n) * sector (wires_unitary T n) μ := by
  rw [edge,occupiedPart,Matrix.mul_assoc,amplify_embed,← Matrix.mul_assoc]
  rfl

theorem edge_zero (h : ¬Branch μ ν) : edge T n μ ν = 0 := by
  apply extend_last (edge_perm μ ν) (fun _ => Commute.zero_left _)
  rw [edge_last,Matrix.zero_mul]
  exact map_orthogonal _ _ _ _ _ (induced_last _) h

end QuantumSwitch.Young.Bell
