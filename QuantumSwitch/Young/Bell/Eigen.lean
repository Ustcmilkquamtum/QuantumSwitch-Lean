import QuantumSwitch.Young.Bell.Edges

/-! # The Bell Gram eigenvalue on each one-box edge -/

open QIT Matrix Equiv
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Young.Bell

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

def level (d : ℕ) (μ ν : YoungDiagram) : ℝ :=
  1 + ((total ν - total μ : ℤ) : ℝ) / (d : ℝ)

theorem gram_edge (μ ν : YoungDiagram) :
    gram T n * edge T n μ ν = level (Fintype.card T) μ ν • edge T n μ ν := by
  let P := sector (action_unitary T n) ν
  let K := X (action T n) (Fin.last n)
  let D := embed (Words n T) (Fin.last n)
  let U := sector (wires_unitary T n) μ
  have hg : Commute P (gram T n) := cut_commutes _ _ _ gram_action
  have hx : P * K = K * P :=
    (lift_X (ρ := action T n) (σ := action T n) P
      (fun i j => (sector_perm _ ν (swap i j)).symm.eq) (Fin.last n)).symm
  have hh : K * (P * D * U) = ((total ν - total μ : ℤ) : ℂ) • (P * D * U) :=
    map_X (action_unitary T n) μ ν (wires_unitary T n) D (induced_last _)
  apply extend_last (fun g => (gram_action g).mul_left (edge_perm μ ν g))
    (fun g => (edge_perm μ ν g).smul_left _)
  rw [Matrix.mul_assoc,Matrix.smul_mul,edge_last]
  change gram T n * (P * D * U) = level (Fintype.card T) μ ν • (P * D * U)
  have hD : gram T n * D = (1 + (Fintype.card T : ℂ)⁻¹ • K) * D := gram_last
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hg.eq,Matrix.mul_assoc P,hD,
    Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
    ← Matrix.mul_assoc P,hx,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc K,Matrix.mul_assoc K,
    hh,smul_smul]
  have hc : (level (Fintype.card T) μ ν : ℂ) =
      1 + (Fintype.card T : ℂ)⁻¹ * ((total ν - total μ : ℤ) : ℂ) := by
    simp [level,div_eq_mul_inv,mul_comm]
  rw [show level (Fintype.card T) μ ν • (P * D * U) =
      (level (Fintype.card T) μ ν : ℂ) • (P * D * U) by ext; simp [Complex.real_smul],
      hc,add_smul,one_smul]

theorem gram_occupied (μ : YoungDiagram) :
    gram T n * occupiedPart T n μ =
      ∑ ν ∈ shapes (n+1), level (Fintype.card T) μ ν • edge T n μ ν := by
  rw [← edge_sum,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => gram_edge _ _

theorem gram_reduces (μ : YoungDiagram) : Commute (gram T n) (occupiedPart T n μ) := by
  have he := congrArg Matrix.conjTranspose (gram_occupied (n := n) (T := T) μ)
  have hg : (gram T n)ᴴ = gram T n := by
    rw [gram,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [conjTranspose_mul,occupied_adjoint,hg,conjTranspose_sum,conjTranspose_smul,
    star_trivial,edge_adjoint] at he
  exact (gram_occupied μ).trans he.symm

end QuantumSwitch.Young.Bell
