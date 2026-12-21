import Accuracy.Optimal.Precision.Signed.Induct
import Accuracy.Optimal.Shared.Signed

/-! # Passing the chain estimate to the reduced record density -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable {T X : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]

def density (f : T × X → ℂ) : CMatrix T := ∑ x, ray fun i => f (i,x)

omit [DecidableEq T] in
theorem density_test (f : T × X → ℂ) (H : CMatrix T) :
    (density f * H).trace.re = energy (H ⊗ₖ (1 : CMatrix X)) f := by
  rw [density,Matrix.trace_mul_comm,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  simp only [mul_ray_trace,realForm,energy,overlap,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul,zero_mul,mul_zero,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Complex.re_sum]
  rw [Finset.sum_comm]
  rfl

theorem density_weight (f : T × X → ℂ) :
    (density f).trace.re = weight f := by
  simpa only [Matrix.mul_one,Matrix.one_kronecker_one,energy_one] using
    density_test f (1 : CMatrix T)

variable {P : Chain k q} {U : Basis k} {A t b z : ℝ}

theorem all_moments
    (h : ∀ u v : Axes k, Nonempty (Account P U u v (gain t) b z))
    (hz : 0 ≤ z) (ht : t^2 < 1) (ha : b + q*z ≤ A*load q k*t^2)
    (I : Finset (Fin q)) :
    SignedMoment (density (Parity.color I (P.run U))) A t := by
  intro u c d hcd x y hx hy
  let v := linkAxes c hx hy
  obtain ⟨H⟩ := h u v
  have he : Signed.probe v c d t = 1 - tiltLink c d x y t := by
    rw [Signed.probe_eq]
    simp [v,linkAxes,hcd.symm]
  rw [density_test,← he,← Parity.run]
  exact ((H.paint I).signed hcd ht hz).trans (Real.exp_le_exp.mpr ha)


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
