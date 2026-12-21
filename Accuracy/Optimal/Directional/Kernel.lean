import Accuracy.Optimal.Directional.Measurement

/-!
# Measurement kernels

The kernel records the effect of each D matrix unit. It uses a fixed
index set even when different outcomes have different remaining output
spaces. This supplies ordinary measurability conditions for the two
integrals.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

variable {X Y : Register}

def kernel (J : Matrix (Fin k × Y) X ℂ) (i j : Fin k) (x y : X) :=
  ∑ a : Y, conj (J (i,a) x) * J (j,a) y

theorem kernel_effect (J : Matrix (Fin k × Y) X ℂ) (i j : Fin k) (x y : X) :
    kernel J i j x y =
      (Jᴴ * (Matrix.single i j (1:ℂ) ⊗ₖ (1 : CMatrix Y)) * J) x y := by
  simp [kernel,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.single_apply,Matrix.one_apply,
    Matrix.kroneckerMap_apply,ite_and,mul_ite,ite_mul,Finset.sum_ite_irrel]

theorem kernel_gram (J : Matrix (Fin k × Y) X ℂ) (x y : X) :
    (Jᴴ * J) x y = ∑ i, kernel J i i x y := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,kernel]

def touched (M : CMatrix (Tape k n × Fin k)) (J : Matrix (Fin k × Y) X ℂ) :=
  let A := ((1 : CMatrix (Tape k n)) ⊗ₖ J).submatrix (Equiv.prodAssoc _ _ _) id
  Aᴴ * (M ⊗ₖ (1 : CMatrix Y)) * A

theorem touched_entry (M : CMatrix (Tape k n × Fin k)) (J : Matrix (Fin k × Y) X ℂ)
    (r s : Tape k n) (x y : X) :
    touched M J (r,x) (s,y) = ∑ j, ∑ i, M (r,i) (s,j) * kernel J i j x y := by
  simp [touched,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel,apply_ite (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kernel,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem bill_touched (M : CMatrix (Tape k n × Fin k)) (J : Matrix (Fin k × Y) X ℂ)
    (f : Tape k n × X → ℂ) :
    bill M J f = energy (touched M J) f := energy_pull _ _ _

end QuantumSwitch.Accuracy.Optimal.Directional
