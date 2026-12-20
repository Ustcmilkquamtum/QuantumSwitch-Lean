import QuantumSwitch.Stinespring.Port.Compression
import QuantumSwitch.Young.Amplify
import QuantumSwitch.Young.Resolvent

/-!
# Central filters on the sender bank

A real linear combination of Schur projectors is Hermitian and commutes
with every wire permutation and every simultaneous change of basis. Its
amplification by the input identity also commutes with the Bell sum.
-/

namespace QuantumSwitch.Port

open QIT Matrix Young Young.Bell
open scoped Kronecker

noncomputable section

variable (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)

def central (c : YoungDiagram → ℝ) : CMatrix (Words n T) :=
  ∑ μ ∈ shapes n, (c μ : ℂ) • schur T n μ

theorem central_adjoint (c : YoungDiagram → ℝ) :
    (central T n c)ᴴ = central T n c := by
  simp only [central, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    schur_adjoint, Complex.star_def, Complex.conj_ofReal]

theorem central_apply (c : YoungDiagram → ℝ) {μ : YoungDiagram} (h : μ ∈ shapes n) :
    central T n c * schur T n μ = (c μ : ℂ) • schur T n μ := by
  rw [central, Matrix.sum_mul, Finset.sum_eq_single_of_mem μ h]
  · rw [Matrix.smul_mul, schur_square]
  · intro ν _ hν
    rw [Matrix.smul_mul, schur_orthogonal T n hν, smul_zero]

theorem central_square (c : YoungDiagram → ℝ) :
    (central T n c)ᴴ * central T n c = ∑ μ ∈ shapes n, ((c μ : ℂ) ^ 2) • schur T n μ := by
  rw [central_adjoint]
  conv_lhs => rhs; rw [central]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun μ h => ?_
  rw [Matrix.mul_smul, central_apply T n c h, smul_smul, sq]

theorem central_perm (c : YoungDiagram → ℝ) (g : Equiv.Perm (Fin n)) :
    Commute (central T n c) (wires T n g) := by
  unfold Commute SemiconjBy
  rw [central, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, (schur_perm T n μ g).eq]

theorem central_tensor (c : YoungDiagram → ℝ) (A : CMatrix T) :
    Commute (central T n c) (Words.tensor (fun _ : Fin n => A)) := by
  unfold Commute SemiconjBy
  rw [central, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, (schur_tensor μ n A).eq]

theorem lift_central (c : YoungDiagram → ℝ) :
    lift (central T n c) = ∑ μ ∈ shapes n, (c μ : ℂ) • lift (schur T n μ) := by
  ext ⟨x,p⟩ ⟨y,q⟩
  simp only [lift, central, Matrix.kronecker_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem lift_schur (μ : YoungDiagram) :
    lift (schur T n μ) = sector (onPorts_unitary T n) μ := by
  classical
  exact (amplify_cut (wires_unitary T n) (onPorts_unitary T n) (fun _ => rfl)
    (fun z => shapeOf z = μ)).symm

theorem gamma_schur (μ : YoungDiagram) : Commute (Γ T n) (lift (schur T n μ)) := by
  rw [lift_schur, sector]
  exact (cut_commutes _ _ _ Γ_perm).symm

theorem gamma_central (c : YoungDiagram → ℝ) : Commute (Γ T n) (lift (central T n c)) := by
  unfold Commute SemiconjBy
  rw [lift_central, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, (gamma_schur T n μ).eq]

end

end QuantumSwitch.Port
