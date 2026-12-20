import Accuracy.TwoSidedCorrection.RecordRoute

/-!
# Cancellation of the unused receiver copies

The same unused state enters both orders, independently of the live
input. Its projection leaves the receiver encoding adjoint exactly.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open Finset Ports Program
open scoped Kronecker

noncomputable section

variable {T U B C : Type} {k : ℕ} [Fintype T] [Fintype U] [Fintype B] [Fintype C]
    [DecidableEq T] [DecidableEq U] [DecidableEq B] [DecidableEq C]

omit [Fintype C] [DecidableEq B] [DecidableEq C] in
theorem carry_single (A : Matrix U T ℂ) (M : Matrix C B ℂ) (v : B → ℂ) :
    (A ⊗ₖ M) * single T v = single U (M *ᵥ v) * A := by
  ext ⟨u,j⟩ x
  simp [Matrix.mul_apply, Fintype.sum_prod_type, single, Matrix.mulVec, dotProduct,
    mul_ite, sum_ite_irrel, Finset.mul_sum, mul_comm,
    mul_left_comm]

omit [Fintype C] [DecidableEq C] in
theorem single_transfer (A : Matrix U T ℂ) (v : B → ℂ) :
    (A ⊗ₖ (1 : Matrix B B ℂ)) * single T v = single U v * A := by
  rw [carry_single, Matrix.one_mulVec]

omit [DecidableEq C] in
theorem single_return (A : Matrix U T ℂ) {M : Matrix C B ℂ} (hm : Mᴴ * M = 1)
    (v : B → ℂ) :
    (single U (M *ᵥ v))ᴴ * (A ⊗ₖ M) = A * (single T v)ᴴ := by
  have hg := carry_single (1 : Matrix U U ℂ) M v
  rw [Matrix.mul_one] at hg
  rw [← hg, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, hm, Matrix.one_mul]
  simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (single_transfer Aᴴ v)

def unusedVector (A : Matrix U T ℂ) (η : Matrix (Words k T) (Words k T) ℂ) :=
  remaining k A *ᵥ stock η

theorem selected_encoding (A : Matrix U T ℂ) (η : Matrix (Words k T) (Words k T) ℂ) :
    selected k A * encoding η = single U (unusedVector A η) * A := by
  rw [select_power, encoding_arrange, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    carry_single]
  rfl

theorem unused_projection {A : Matrix U T ℂ} (ha : Aᴴ * A = 1)
    (η : Matrix (Words k T) (Words k T) ℂ) :
    (single U (unusedVector A η))ᴴ * selected k A = A * (encoding η)ᴴ := by
  rw [select_power, encoding_arrange, conjTranspose_submatrix]
  have ht := congrArg (fun X => X.submatrix id (arrange k T T))
    (single_return A (remaining_iso ha) (stock η))
  simpa only [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.submatrix_id_id,
    unusedVector] using ht

theorem stock_normalized [Nonempty T] (η : Matrix (Words k T) (Words k T) ℂ)
    (hη : (η * ηᴴ).trace = 1) :
    ∑ u, (starRingEnd ℂ) (stock η u) * stock η u = 1 := by
  obtain ⟨x⟩ : Nonempty T := inferInstance
  have h := encoding_gram η
  rw [Matrix.trace_mul_comm, hη, one_smul, encoding_arrange, conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at h
  simpa [single, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite (starRingEnd ℂ)]
    using congrFun (congrFun h x) x

theorem unused_normalized [Nonempty T] [Nonempty U] {A : Matrix U T ℂ} (ha : Aᴴ * A = 1)
    (η : Matrix (Words k T) (Words k T) ℂ) (hη : (η * ηᴴ).trace = 1) :
    ∑ u, (starRingEnd ℂ) (unusedVector A η u) * unusedVector A η u = 1 := by
  obtain ⟨x⟩ : Nonempty U := inferInstance
  have he := single_return (1 : Matrix U U ℂ) (remaining_iso ha) (stock η)
  have hh := congrArg (fun X => X * single U (stock η)) he
  rw [Matrix.mul_assoc, carry_single, Matrix.mul_one, Matrix.one_mul,
    single_isometry (stock_normalized η hη)] at hh
  simpa [single, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite (starRingEnd ℂ), unusedVector]
    using congrFun (congrFun hh x) x

end

end QuantumSwitch.Accuracy.TwoSided.Routing
