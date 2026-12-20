import QuantumSwitch.Stinespring.Applications.Counting.Detector
import QuantumSwitch.Stinespring.Applications.Petz.Adjoint

/-!
# Detector expectation and the invariance of a system observable

Coordinates are in the detector basis. A distinguished zero-weight
outcome may be dropped from the expectation without changing it.
-/

namespace QuantumSwitch.Counting

open QIT Matrix
open scoped Kronecker ComplexConjugate

noncomputable section

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
    {A : Channel T T} (v : Dilation A E)

def observable (g : E → ℝ) : CMatrix E := diagonal fun i => (g i : ℂ)

theorem observable_sum (g : E → ℝ) :
    observable g = ∑ i : E, (g i : ℂ) • Matrix.single i i (1 : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [observable,Matrix.sum_apply,Matrix.single_apply]
  · simp [observable,Matrix.sum_apply,Matrix.single_apply,ite_and,h]

omit [Fintype E] in
theorem observable_adjoint (g : E → ℝ) : (observable g)ᴴ = observable g := by
  ext i j
  by_cases h : i = j
  · simp [observable,h]
  · simp [observable,h,Ne.symm h]

theorem adjoint_invariant (W : Matrix.unitaryGroup E ℂ) (Y : CMatrix T) :
    (v.rotate W).iso.matrixᴴ * (Y ⊗ₖ (1 : CMatrix E)) * (v.rotate W).iso.matrix =
      v.iso.matrixᴴ * (Y ⊗ₖ (1 : CMatrix E)) * v.iso.matrix :=
  (Petz.adjoint_dilation _ _).symm.trans (Petz.adjoint_dilation _ _)

theorem record_diagonal (ρ : State T) (i : E) (x : T) :
    (v.iso.matrix * ρ.matrix * v.iso.matrixᴴ) (x,i) (x,i) = record v ρ.matrix i x x := by
  simp only [record,kraus,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rfl

theorem expectation (ρ : State T) (g : E → ℝ) :
    ((v.iso.matrix * ρ.matrix * v.iso.matrixᴴ) *
      ((1 : CMatrix T) ⊗ₖ observable g)).trace =
      ∑ i, (g i : ℂ) * probability v ρ i := by
  have he : (1 : CMatrix T) ⊗ₖ observable g =
      Matrix.diagonal (fun x : T × E => (g x.2 : ℂ)) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases h : x = y <;> by_cases e : i = j <;>
      simp [observable,h,e]
  rw [he,Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.diag_apply,Matrix.mul_diagonal,record_diagonal,probability,
    Matrix.trace,Finset.mul_sum,mul_comm]

theorem zero_outcome (ρ : State T) (g : E → ℝ) (z : E) (hz : g z = 0) :
    ((v.iso.matrix * ρ.matrix * v.iso.matrixᴴ) *
      ((1 : CMatrix T) ⊗ₖ observable g)).trace =
      ∑ i ∈ Finset.univ.erase z, (g i : ℂ) * probability v ρ i := by
  rw [expectation,← Finset.add_sum_erase _ _ (Finset.mem_univ z),hz,
    Complex.ofReal_zero,zero_mul,zero_add]

end

end QuantumSwitch.Counting
