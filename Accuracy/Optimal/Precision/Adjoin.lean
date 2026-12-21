import Accuracy.Optimal.Precision.LocalPrices

/-!
# Adding spectator factors to a positive test

The equivalence remembers where both the active and idle coordinates
are located in the physical output.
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

open scoped MatrixOrder ComplexOrder

variable {X Y D : Type} [DecidableEq D]

def adjoin (E : Y ≃ X × D) : CMatrix X →ₗ[ℂ] CMatrix Y where
  toFun M := Iso.perm (M ⊗ₖ (1 : CMatrix D)) E E
  map_add' M N := by
    ext x y
    simp [Iso.perm, add_mul]
  map_smul' z M := by
    ext x y
    simp [Iso.perm,mul_assoc]

namespace adjoin

variable (E : Y ≃ X × D)

theorem entry (M : CMatrix X) (x y : Y) :
    adjoin E M x y = M (E x).1 (E y).1 * (1 : CMatrix D) (E x).2 (E y).2 := rfl

theorem adjoint (M : CMatrix X) :
    (adjoin E M)ᴴ = adjoin E Mᴴ := by
  change Iso.perm ((M ⊗ₖ (1 : CMatrix D))ᴴ) E E = _
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  rfl

theorem one [DecidableEq X] [DecidableEq Y] : adjoin E 1 = 1 := by
  ext x y
  simp only [entry,Matrix.one_apply,ite_mul,one_mul,zero_mul,← ite_and,← Prod.ext_iff,
    Equiv.apply_eq_iff_eq]

theorem scale (a : ℝ) (M : CMatrix X) :
    adjoin E (a • M) = a • adjoin E M := by
  ext x y
  simp only [entry,Matrix.smul_apply,smul_mul_assoc]

variable [Fintype X] [Fintype Y] [Fintype D]

theorem mul (M N : CMatrix X) : adjoin E M * adjoin E N = adjoin E (M*N) := by
  change Iso.perm (M ⊗ₖ (1 : CMatrix D)) E E *
    Iso.perm (N ⊗ₖ (1 : CMatrix D)) E E = _
  rw [Iso.perm_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rfl

theorem bound {a : ℝ} {M : CMatrix X} (h : Bound a M) : Bound a (adjoin E M) :=
  h.tensor_right.permute E E

omit [Fintype Y] in
theorem positive {M : CMatrix X} (h : 0 ≤ M) : 0 ≤ adjoin E M :=
  ((h.posSemidef.kronecker Matrix.PosSemidef.one).submatrix E).nonneg

omit [Fintype Y] in
theorem mono {M N : CMatrix X} (h : M ≤ N) : adjoin E M ≤ adjoin E N := by
  rw [← sub_nonneg,← map_sub]
  exact positive _ (sub_nonneg.mpr h)

theorem projection {M : CMatrix X} (h : IsStarProjection M) :
    IsStarProjection (adjoin E M) :=
  ⟨show _ = _ by rw [mul,h.isIdempotentElem.eq],
   show (adjoin E M)ᴴ = _ by rw [adjoint,show Mᴴ = M from h.isSelfAdjoint]⟩

theorem transport (M : CMatrix X) (v : Y → ℂ) (x : X) (d : D) :
    (adjoin E M *ᵥ v) (E.symm (x,d)) =
      (M *ᵥ fun i => v (E.symm (i,d))) x := by
  rw [Matrix.mulVec,dotProduct,← E.symm.sum_comp,Fintype.sum_prod_type]
  simp [entry,Matrix.one_apply,mul_ite,ite_mul,Matrix.mulVec,dotProduct]

theorem decompose (M : CMatrix X) (u v : Y → ℂ) :
    overlap u (adjoin E M *ᵥ v) =
      ∑ d, overlap (fun x => u (E.symm (x,d))) (M *ᵥ fun i => v (E.symm (i,d))) := by
  rw [overlap,← E.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [transport,overlap]

end adjoin

open Moments Shared

namespace SiteOp

variable {T : Type} [DecidableEq T] {q : ℕ} (s : Fin q)

def applyAt : CMatrix T →ₗ[ℂ] CMatrix (Words q T) where
  toFun := atSite s
  map_add' A B := by
    ext x y
    rw [Matrix.add_apply,atSite_entry,atSite_entry,atSite_entry,Matrix.add_apply]
    split <;> simp
  map_smul' z A := by
    ext x y
    change _ = (z • atSite s A) x y
    rw [Matrix.smul_apply,atSite_entry,atSite_entry,Matrix.smul_apply]
    split <;> simp

theorem sum {I : Type} (D : Finset I) (f : I → CMatrix T) :
    (∑ i ∈ D, atSite s (f i)) = atSite s (∑ i ∈ D, f i) := (map_sum (applyAt s) f D).symm

theorem scalar (c : ℂ) (M : CMatrix T) : atSite s (c • M) = c • atSite s M :=
  map_smul (applyAt s) c M

theorem mul [Fintype T] (M N : CMatrix T) :
    atSite s M * atSite s N = atSite s (M*N) := by
  rw [← atSite_lone,← atSite_lone,← atSite_lone,kernel_comp]
  refine congrArg kernel (funext fun i => ?_)
  by_cases h : i = s <;> simp [lone,h]

end SiteOp

end QuantumSwitch.Accuracy.Optimal.Precision
