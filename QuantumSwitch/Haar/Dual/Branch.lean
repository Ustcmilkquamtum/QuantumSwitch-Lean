import QuantumSwitch.Haar.Dual.Cycle

/-!
# The distinguished-leg eigenvalue on a one-box branch
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ} {μ ν : YoungDiagram}

theorem leg_subgroup (μ : YoungDiagram) :
    leg (sector (wires_unitary T (n+1)).subgroup μ) = amp T (schur T n μ) := by
  let e := (splitEnd T n).symm
  let M := (1 : CMatrix (Words (n+1) T)).submatrix id e
  have h (A : CMatrix (Words (n+1) T)) : A * M = M * leg A := by
    change A * (1 : CMatrix _).submatrix id e =
      (1 : CMatrix _).submatrix id e * A.submatrix e e
    rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, mul_ite]
  have he := restriction_map (wires_unitary T (n+1)) μ (onPorts_unitary T n) M
    (fun g => by rw [h, leg_fix]; rfl)
  rw [h, ← amplify_schur] at he
  have hm : Mᴴ * M = 1 := by
    ext i j
    simp [M, Matrix.mul_apply, Matrix.one_apply, apply_ite, eq_comm]
  have hb := congrArg (Mᴴ * ·) he
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, Matrix.one_mul, Matrix.one_mul] at hb
  exact hb

def edge (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (μ ν : YoungDiagram) :
    CMatrix (Space T n) := leg (schur T (n+1) ν) * amp T (schur T n μ)

theorem edge_zero (hb : ¬ Branch μ ν) : edge T n μ ν = 0 := by
  rw [edge, ← leg_subgroup, ← map_mul, schur, restriction_orthogonal _ _ _ hb, map_zero]

theorem edge_comm (μ ν : YoungDiagram) :
    Commute (amp T (schur T n μ)) (leg (schur T (n+1) ν)) := by
  rw [← leg_subgroup]
  exact (subgroup_sector_commutes (wires_unitary T (n+1)) μ ν).map leg

theorem edge_eigen {i j d : ℕ} (h : Adds μ ν (i,j)) :
    leg (offset T n d) * edge T n μ ν =
      (((d : ℝ) + node μ i : ℝ) : ℂ) • edge T n μ ν := by
  rw [edge, ← leg_subgroup, ← map_mul, ← map_mul, offset, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, schur, restriction_X, ← add_smul,
    map_smul, Complex.ofReal_add, Complex.ofReal_natCast, ← h.node, Complex.ofReal_intCast]

theorem edge_sum (μ : YoungDiagram) :
    ∑ ν ∈ shapes (n+1), edge T n μ ν = amp T (schur T n μ) := by
  simp only [edge, ← Matrix.sum_mul, ← map_sum, schur_sum, map_one, Matrix.one_mul]

theorem edge_sum_left (ν : YoungDiagram) :
    ∑ μ ∈ shapes n, edge T n μ ν = leg (schur T (n+1) ν) := by
  simp only [edge, ← Matrix.mul_sum, ← map_sum, schur_sum, map_one, Matrix.mul_one]

end QuantumSwitch.Haar.Dual
