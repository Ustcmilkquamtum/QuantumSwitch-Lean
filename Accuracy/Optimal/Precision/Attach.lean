import Accuracy.Optimal.Precision.Conditional

/-!
# Composition and adjoint rules for private output operators
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript

namespace PhysicalPlan

variable {q : ℕ}
    (C : Circuit k K (2*q)) (P : Recording k K q)
    (U V : CMatrix (Private C P)) (Z W : CMatrix (Fin k))

theorem attach_one :
    attach C P 1 1 = 1 := by
  rw [attach,Matrix.one_kronecker_one,Matrix.one_kronecker_one]

theorem attach_zero : attach C P 0 Z = 0 := by
  rw [attach,Matrix.zero_kronecker,Matrix.kronecker_zero]

theorem attach_sub :
    attach C P (U - V) Z = attach C P U Z - attach C P V Z := by
  ext i j
  simp only [attach,Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul,mul_sub]

theorem attach_neg : attach C P (1 - U) 1 = 1 - attach C P U 1 := by
  rw [attach_sub,attach_one]

theorem attach_mul :
    attach C P U Z * attach C P V W = attach C P (U*V) (Z*W) := by
  simp only [attach,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem attach_star :
    (attach C P U Z)ᴴ = attach C P Uᴴ Zᴴ := by
  simp only [attach,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem attach_projection (h : IsStarProjection U) :
    IsStarProjection (attach C P U 1) := by
  refine ⟨?_,?_⟩
  · change attach C P U 1 * attach C P U 1 = attach C P U 1
    rw [attach_mul,h.isIdempotentElem.eq,Matrix.one_mul]
  · change (attach C P U 1)ᴴ = attach C P U 1
    rw [attach_star,Matrix.conjTranspose_one,show Uᴴ = U from h.isSelfAdjoint]

end PhysicalPlan

variable {X : Type} [Fintype X]

theorem Filtration.Mark.project_zero {F : Filtration X} {t : ℕ} {A : CMatrix X}
    (h : F.Mark t A) (hp : IsStarProjection A) {v : X → ℂ} (hv : F.Past t v) :
    A *ᵥ v = 0 := by
  have ho := hv.orthogonal (h.blind.touch hv)
  have hg : Aᴴ * A = A := by
    rw [show Aᴴ = A from hp.isSelfAdjoint,hp.isIdempotentElem.eq]
  have hz : (weight (A *ᵥ v) : ℂ) = 0 := by
    have ht := adjoint_pair Aᴴ v (A *ᵥ v)
    rw [Matrix.conjTranspose_conjTranspose,Matrix.mulVec_mulVec,hg,ho,overlap_self] at ht
    exact ht.symm
  have h0 := Complex.ofReal_eq_zero.mp hz
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset X)) => sq_nonneg ‖(A *ᵥ v) j‖)).mp h0 i
    (Finset.mem_univ _)
  simpa using hi

end QuantumSwitch.Accuracy.Optimal.Precision
