import Accuracy.Optimal.Moments.Orient
import Accuracy.Optimal.Moments.LiftInterp

/-! # Integrated column estimate by one finite quadrature -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

def bundleMass (c e : Bit) (v : Fin k → ℂ) (m : ℕ) (w : Packed L k q X) (x : Sample k) :=
  Column.mass (bundle q X (L.Space (Data k)) c e v (outcome c e false x)) m (observed w x)

omit [NeZero k] in
theorem bundleMean (hne : c ≠ e) (hv : weight v = 1) (P : Column.Average k m)
    (w : Packed L k q X) (x : Sample k) :
    bundleMass c e v m w x =
      symDimension k m * ∑ t, P.prob t * readCost (directions c (P.unit t) hv) c e w m x := by
  rw [bundleMass,P.mass_identity _ (bundle_comm hne _ _ _ _ _)]
  exact congrArg (symDimension k m * ·) (Finset.sum_congr rfl fun t _ => by
    rw [random_bundle (P.unit t) hv hne]; rfl)

theorem bundleInt (hne : c ≠ e) (hv : weight v = 1) (m : ℕ) (w : Packed L k q X) :
    Integrable (bundleMass c e v m w) (standard (Data k × Data k)) := by
  obtain ⟨P⟩ := Column.existsAverage (k := k) m
  rw [show bundleMass c e v m w = _ from funext (bundleMean hne hv P w)]
  exact (integrable_finsetSum _ fun t _ => (readIntegral _ _ _ _ _).1.const_mul _).const_mul _

namespace Chain.DataBounds
variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem high (hne : c ≠ e) (hv : weight v = 1) (hm : 0 < m) (h₁ : 4*m ≤ k)
    (hw : window A*((m+m:ℕ):ℝ) ≤ k)
    {w : Packed L k q P.Last} (ht : Tracks a P.run w)
    (hr : ∀ u, Ready (mix u L q) (width A (load q k)) (exponent A) w) :
    (∫ x, bundleMass c e v m w x ∂standard (Data k × Data k)) ≤
      symDimension k m * ((readRate A*q)^m)^2 := by
  obtain ⟨G⟩ := Column.existsAverage (k := k) m
  simp_rw [bundleMean hne hv G w]
  rw [integral_const_mul,integral_finsetSum _ fun t _ =>
    (readIntegral (directions c (G.unit t) hv) c e w m).1.const_mul _]
  simp_rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (symDimension_pos (NeZero.pos _) m).le
  refine (Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    mul_le_mul_of_nonneg_left (h.read_bound (directions c (G.unit t) hv) hm h₁ hw hne ht (hr _))
      (G.positive t))).trans_eq ?_
  rw [← Finset.sum_mul,G.total,one_mul]

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
