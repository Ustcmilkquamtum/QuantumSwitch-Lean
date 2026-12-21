import Accuracy.Optimal.Precision.MomentForm
import Accuracy.Optimal.Precision.MetricDerivative

/-!
# Finite response diagrams

Haar averaging takes place on the coefficients of a fixed finite sum.
Consequently the metric derivative has the same expression before and
after averaging. The inverse factors at the marked slot cancel first.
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
open Gaussian

namespace Prior

variable {n : ℕ} (C : Circuit k K n)
abbrev Label := C.env × (Fin n → Env k K) × (Fin n → Env k K)
abbrev Table := Label C → Pair k → Pair k → ℂ

def evaluate (p r : Pair k) (M : Factors k K n) : Table C →ₗ[ℂ] ℂ where
  toFun A := ∑ d, A d p r * kernel M d.2.1 d.2.2
  map_add' A B := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a A := by simp [Finset.mul_sum,mul_assoc]

def response (z : ℝ) (A : Table C) : Form k :=
  fun x => Matrix.of fun p r => evaluate C p r (moments (matrix z x)) A

def measured (P Z : CMatrix (Pair k)) : Table C →ₗ[ℂ] ℂ :=
  ∑ p, ∑ r, (P p r) • evaluate C p r (moments Z)

def detected (Z : CMatrix (Pair k)) : Table C →ₗ[ℂ] ℂ :=
  ((k : ℂ)⁻¹)^2 • (∑ p, ∑ r, ∑ s ∈ even n,
    evaluate C p r (update (moments Z) s (relief p r)))

theorem measured_response (P : CMatrix (Pair k)) (z : ℝ) (x : Point k) (A : Table C) :
    measured C P (matrix z x) A = contract P (response C z A x) := by
  simp [measured,response,contract,LinearMap.sum_apply]

theorem smooth_response (z : ℝ) (A : Table C) : Smooth (response C z A) := by
  intro p q
  simp only [response,Matrix.of_apply,evaluate,LinearMap.coe_mk,AddHom.coe_mk]
  exact ContDiff.sum (fun i _ => contDiff_const.mul (kernel_regular z i.2.1 i.2.2))

theorem wir_response (z : ℝ) (A : Table C) (x : Point k) (p r : Pair k) :
    wir (p,r) (fun y => response C z A y p r) x =
      (size k z : ℂ) * ∑ s ∈ even n,
        evaluate C p r (update (moments (matrix z x)) s (relief p r)) A := by
  let f := fun (d : Label C) (y : Point k) =>
    A d p r * kernel (moments (matrix z y)) d.2.1 d.2.2
  have hd (i : Label C) := (kernel_regular z i.2.1 i.2.2).differentiable (by simp) x
  change wir (p,r) (fun y => ∑ i, f i y) x = _
  rw [wir_sum _ _ (F := f) (fun i _ => (differentiableAt_const _).mul (hd i))]
  simp only [f,wir_const_mul _ _ (hd _),kernel_forward,evaluate,LinearMap.coe_mk,
    AddHom.coe_mk,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem signal_response [NeZero k] {z : ℝ} (hz : 0 < z) (A : Table C) (x : Point k) :
    signal z (response C z A) x = detected C (matrix z x) A := by
  simp only [signal,wir_response,← Finset.mul_sum,detected,LinearMap.smul_apply,
    LinearMap.sum_apply,smul_eq_mul,factor]
  have hs : (size k z : ℂ) ≠ 0 := by exact_mod_cast (size_pos k hz).ne'
  rw [mul_assoc,inv_mul_cancel_left₀ hs]

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
