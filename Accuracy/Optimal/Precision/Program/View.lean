import Accuracy.Optimal.Precision.Program.Bell
import Accuracy.Optimal.Precision.FreshControl

/-! # Slices of the chronological cut with the reference and last release isolated -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

open Transcript
variable {n : ℕ} {Y M : Register}

abbrev Scene (k n : ℕ) (Y M : Register) :=
  Tape k n × Tape k n × Y × M

def arrange (k n : ℕ) (Y M : Register) :
    Scene k n Y M × Face k ≃ Boundary k (n+1) n Y M where
  toFun p := ((snocA k n n).symm ((p.1.1,p.1.2.1,p.2.1),p.2.2),p.1.2.2)
  invFun u := let t := snocA k n n u.1
              ((t.1.1,t.1.2.1,u.2),t.1.2.2,t.2)
  left_inv p := by simp
  right_inv u := by simp

def piece (v : Boundary k (n+1) n Y M → ℂ) (z : Scene k n Y M) : Face k → ℂ :=
  fun b => v (arrange k n Y M (z,b))

theorem piece_weight (v : Boundary k (n+1) n Y M → ℂ) :
    weight v = ∑ z, weight (piece v z) := by
  rw [weight,← Equiv.sum_comp (arrange k n Y M),Fintype.sum_prod_type]
  rfl

theorem piece_test (A : CMatrix (Boundary k (n+1) n Y M)) (V : Scene k n Y M → CMatrix (Face k))
    (v : Boundary k (n+1) n Y M → ℂ)
    (h : ∀ z, piece (A *ᵥ v) z = V z *ᵥ piece v z) :
    testReal A v = ∑ z, testReal (V z) (piece v z) := by
  rw [testReal,overlap,← Equiv.sum_comp (arrange k n Y M),Fintype.sum_prod_type,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [testReal,← h]
  rfl

theorem piece_mat (A : CMatrix (Boundary k (n+1) n Y M)) (V : Scene k n Y M → CMatrix (Face k))
    (h : ∀ z t b d, A (arrange k n Y M (z,b)) (arrange k n Y M (t,d)) =
      if z = t then V z b d else 0)
    (v : Boundary k (n+1) n Y M → ℂ) (z : Scene k n Y M) :
    piece (A *ᵥ v) z = V z *ᵥ piece v z := by
  ext b
  rw [piece,Matrix.mulVec,dotProduct,← Equiv.sum_comp (arrange k n Y M),
    Fintype.sum_prod_type,Finset.sum_comm]
  simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem piece_control (V : M → CMatrix (Release k)) (Z : CMatrix (Fin k))
    (v : Boundary k (n+1) n Y M → ℂ) (z : Scene k n Y M) :
    piece (control Y (fun m => appear (snocA k n n) (referee Z n n) (V m)) *ᵥ v) z =
      (Z ⊗ₖ V z.2.2.2) *ᵥ piece v z := by
  apply piece_mat _ (fun t => Z ⊗ₖ V t.2.2.2)
  rintro ⟨a,b,u⟩ ⟨c,d,t⟩ x y
  simp only [arrange,Equiv.coe_fn_mk,control_entry,appear_entry,Equiv.apply_symm_apply,
    referee,Matrix.kroneckerMap_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
