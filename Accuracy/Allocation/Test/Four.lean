import Accuracy.Allocation.Test.Phase

/-! # The first Fourier coefficient by exact four-phase polarization -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {X : Type} [Fintype X] [DecidableEq X]

def four (X : Type) : (ℂ → CMatrix X) →ₗ[ℂ] CMatrix X where
  toFun := fun F => (2:ℂ)⁻¹ • ((F 1 - F (-1)) - Complex.I • (F Complex.I - F (-Complex.I)))
  map_add' := by
    intro F G
    simp only [Pi.add_apply]
    module
  map_smul' := by
    intro z G
    simp only [RingHom.id_apply,Pi.smul_apply]
    module

def interference (A B C D : Ket X) (z : ℂ) : CMatrix X :=
  (bitScale • (A + z • B)) * (bitScale • (C + z • D))ᴴ

omit [Fintype X] [DecidableEq X] in
theorem odd_part (A B C D : Ket X) (z : ℂ) :
    interference A B C D z - interference A B C D (-z) =
      z • (B*Cᴴ) + (star z) • (A*Dᴴ) := by
  simp only [interference,Matrix.conjTranspose_smul,show star bitScale = bitScale from bell_real,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul bitScale bitScale,half]
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_neg,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  module

omit [Fintype X] [DecidableEq X] in
theorem four_interference (A B C D : Ket X) :
    four X (interference A B C D) = B * Cᴴ := by
  simp only [four,LinearMap.coe_mk,AddHom.coe_mk,odd_part,star_one,one_smul,
    Complex.star_def,Complex.conj_I,smul_add,smul_smul Complex.I,Complex.I_mul_I,mul_neg]
  module

theorem four_bound {F : ℂ → CMatrix X} {b : ℝ} (h : ∀ z, ‖z‖ = 1 → traceNorm (F z) ≤ b) :
    traceNorm (four X F) ≤ 2*b := by
  have h₂ (z : ℂ) (hz : ‖z‖ = 1) : traceNorm (F z - F (-z)) ≤ 2*b := by
    rw [two_mul]
    exact (distance_triangle _ _).trans (add_le_add (h z hz) (h (-z) (by simpa using hz)))
  simp only [four,LinearMap.coe_mk,AddHom.coe_mk,trace_smul_norm,norm_inv,Complex.norm_ofNat]
  have h₁ := distance_triangle (F 1 - F (-1)) (Complex.I • (F Complex.I - F (-Complex.I)))
  rw [trace_smul_norm,Complex.norm_I,one_mul] at h₁
  linarith [h₂ 1 norm_one,h₂ Complex.I Complex.norm_I]

omit [Fintype X] [DecidableEq X] in
theorem four_sum {Y : Type} [Fintype Y] (V : Y → ℂ → CMatrix X) :
    four X (fun z => ∑ i, V i z) = ∑ i, four X (V i) := by
  rw [← map_sum]
  congr 1
  ext
  simp

end QuantumSwitch.Accuracy.Allocation.Test
