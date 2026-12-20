import Accuracy.TwoSidedCorrection.ProgramWires
import Accuracy.TwoSidedCorrection.LateDilation
import QuantumSwitch.Channels.Words

/-!
# The physical late program in the target-first ordering

The estimator below depends on the dimensions and uses exactly n copies.
The isometry V only appears in the purification used to analyze its error.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {n : ℕ} {ι β : Type} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β] [Nonempty ι]

abbrev Late (n : ℕ) (ι β : Type) := Words n (ι × β) × Words n ι

def lateVector (n : ℕ) (V : Matrix (ι × β) ι ℂ) (u : Late n ι β) :=
  copies (Fin n) (purified V) u.1 u.2

def lateOrder (n : ℕ) (ι β : Type) :
    (ι × β × Late n ι β) ≃ (((ι × β) × Words n (ι × β)) × Words n ι) where
  toFun p := (((p.1,p.2.1),p.2.2.1),p.2.2.2)
  invFun p := (p.1.1.1,p.1.1.2,p.1.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def lateSelect (n : ℕ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β] :=
  let e := lateOrder n ι β
  (clipped (estimator (Fin n) (ι × β) ι (Fintype.card ι))).submatrix e e

omit [DecidableEq β] in
theorem lateVector_normalized (V : Matrix (ι × β) ι ℂ) (hv : Vᴴ * V = 1) :
    ∑ a, (starRingEnd ℂ) (lateVector n V a) * lateVector n V a = 1 := by
  have h : ((copies (Fin n) (purified V)) * (copies (Fin n) (purified V))ᴴ).trace = 1 := by
    rw [copies_adjoint, copies_mul, copies_trace, purified_normalized V hv]
    simp
  simpa [lateVector, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply, mul_comm] using h

omit [Nonempty ι] [Fintype β] in
theorem late_embedding (V : Matrix (ι × β) ι ℂ) :
    spectator ι (single β (lateVector n V)) =
      (embed (ι × β) (copies (Fin n) (purified V))).submatrix (lateOrder n ι β) id := by
  ext ⟨i,b,u,v⟩ ⟨j,c⟩
  simp [spectator, single, lateVector, lateOrder, embed, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

omit [Nonempty ι] in
theorem lateSelect_adjoint : (lateSelect n ι β)ᴴ = lateSelect n ι β := by
  rw [lateSelect, conjTranspose_submatrix, clipped_hermitian]

omit [Nonempty ι] in
theorem lateSelect_norm : ‖lateSelect n ι β‖ ≤ 2 := by
  let e := lateOrder n ι β
  exact (norm_submatrix_le _ e.injective e.injective).trans (clipped_norm _)

theorem lateSelect_error [NeZero n] (V : Matrix (ι × β) ι ℂ) (hv : Vᴴ * V = 1) :
    let p := lateSelect n ι β
    let f := spectator ι (single β (lateVector n V))
    let E := p * f - f * (live V * (live V)ᴴ)
    ‖E‖ ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 / n ∧
      ‖fᴴ * E‖ ≤ (Fintype.card ι : ℝ) ^ 2 / n := by
  intro p f E
  let e := lateOrder n ι β
  let M := clipped (estimator (Fin n) (ι × β) ι (Fintype.card ι))
  let U := embed (ι × β) (copies (Fin n) (purified V))
  let A := programError M U (V * Vᴴ)
  have he : E = A.submatrix e id := by
    have h : f = U.submatrix e id := late_embedding _
    have h₁ : U.submatrix e id * (V * Vᴴ) = (U * (V * Vᴴ)).submatrix e id := by
      simpa using Matrix.submatrix_mul_equiv U (V * Vᴴ) e (Equiv.refl _) id
    rw [show E = p * f - f * (live V * (live V)ᴴ) by rfl, live_range, h, h₁]
    change M.submatrix e e * U.submatrix e id - _ = (M * U - _).submatrix e id
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_sub]
    rfl
  have hb : fᴴ * E = Uᴴ * A := by
    rw [show f = U.submatrix e id from late_embedding _, he, conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := late_estimator (ι := Fin n) V hv
  rw [Fintype.card_fin] at h₁ h₂
  rw [hb, he]
  exact ⟨(pow_le_pow_left₀ (norm_nonneg _) (norm_submatrix_le A e.injective
    Function.injective_id) 2).trans h₂,h₁⟩

end

end QuantumSwitch.Accuracy.TwoSided.Program
