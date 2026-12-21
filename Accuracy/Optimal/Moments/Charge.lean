import Accuracy.Optimal.Moments.VisibleFit
import Accuracy.Optimal.Moments.PayCut

/-! # Scalar accounting under a single common outcome law -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

structure Charge {k : ℕ} (f : Sample k → ℝ) (B : ℝ) : Prop where
  int : Integrable f (standard (Data k × Data k))
  bound : (∫ x, f x ∂standard (Data k × Data k)) ≤ B

namespace Charge
variable {f g : Sample k → ℝ}

omit [NeZero k]

theorem pay (h : Charge f A) (hb : A ≤ B) : Charge f B := ⟨h.int,h.bound.trans hb⟩

theorem add (h : Charge f A) (g' : Charge g B) : Charge (fun x => f x + g x) (A+B) := by
  refine ⟨h.int.add g'.int,?_⟩
  rw [integral_add h.int g'.int]
  exact add_le_add h.bound g'.bound

theorem times (h : Charge f A) {a : ℝ} (ha : 0 ≤ a) : Charge (fun x => a*f x) (a*A) := by
  refine ⟨h.int.const_mul a,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound ha

theorem divide (h : Charge f A) (ha : 0 ≤ B) : Charge (fun x => f x / B) (A/B) := by
  simp_rw [div_eq_inv_mul]
  exact h.times (inv_nonneg.mpr ha)

theorem sum {I : Type} (s : Finset I) {f : I → Sample k → ℝ}
    (h : ∀ i ∈ s, Charge (f i) A) : Charge (fun x => ∑ i ∈ s, f i x) (s.card*A) := by
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).int),?_⟩
  rw [integral_finsetSum _ (fun i hi => (h i hi).int)]
  simpa using Finset.sum_le_sum (s := s) (fun i hi => (h i hi).bound)

theorem total (ξ : Packed L k q X) (hv : weight ξ ≤ A) : Charge (readWeight ξ) A :=
  ⟨(observed_total ξ).1,(observed_total ξ).2.le.trans hv⟩

end Charge

theorem VisibleFit.charge (ha : 1 ≤ A) (hL : 1 ≤ load q k)
    (p : Panel k (width A (load q k))) {U d : ℝ} (hu : 1 ≤ U) (hd : d ≤ k*U)
    {ξ : Packed L k q X} (h : VisibleFit (width A (load q k)) (Real.exp (exponent A*k)) ξ)
    (hw : weight ξ ≤ Real.exp (-d)) :
    Charge (fun x => p.cover (guardRate A*k*U) x * readWeight ξ x)
      (coverPrice A*q*U^2*Real.exp (-d)) := by
  have hb : 1 ≤ Real.exp (exponent A*k) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (exponent_nn ha) (Nat.cast_nonneg _))
  have hp := h.paid hb (width_ge ha hL) p (guardRate A*k*U)
  exact ⟨hp.1,hp.2.trans (payment ha hL hu hd hw)⟩

end QuantumSwitch.Accuracy.Optimal.Moments
