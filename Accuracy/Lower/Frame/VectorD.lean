import Accuracy.Lower.Frame.Columns
import Accuracy.Lower.Frame.Orthogonal

/-!
# Coordinatewise Haar derivatives and integration by parts

These finite-dimensional rules apply to the entire output vector,
including the full query-record history and the last memory.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {E U W : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype U]
    {i j : E} {f d a g e b : Haar.Frame E → U → ℂ}

def VectorD (i j : E) (f d a : Haar.Frame E → U → ℂ) :=
  ∀ x, Haar.HasD i j (fun V => f V x) (fun V => d V x) (fun V => a V x)

namespace VectorD

omit [Fintype U] [Nonempty E] in
theorem continuous (h : VectorD i j f d a) : Continuous f := continuous_pi fun x =>
  (h x).continuous

omit [Fintype U] [Nonempty E] in
theorem continuous_first (h : VectorD i j f d a) : Continuous d := continuous_pi fun x =>
  (h x).continuous_first

omit [Fintype U] [Nonempty E] in
theorem continuous_second (h : VectorD i j f d a) : Continuous a := continuous_pi fun x =>
  (h x).continuous_second

theorem comp (h : VectorD i j f d a) (L : (U → ℂ) →ₗ[ℂ] (W → ℂ)) :
    VectorD i j (fun V => L (f V)) (fun V => L (d V)) (fun V => L (a V)) := by
  classical
  have he (v : U → ℂ) (w : W) : L v w = ∑ x, v x * L (ket x) w := by
    have hv : (∑ x, v x • ket x) = v := by
      funext y
      simp [ket]
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun z => L z w) hv.symm
  intro w
  simp only [he (f _), he (d _), he (a _)]
  exact Haar.HasD.sum Finset.univ fun x _ => (h x).mul_const _

theorem ibp (h : VectorD i j f d a) (k : VectorD i j g e b) :
    (∫ V, overlap (f V) (e V) ∂unitaryHaarMeasure) =
      ∫ V, overlap (a V) (g V) ∂unitaryHaarMeasure := by
  unfold overlap
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun x _ => (h x).integration_by_parts (k x)
  · exact fun x _ => Haar.integrable ((h x).continuous_second.star.mul (k x).continuous)
  · exact fun x _ => Haar.integrable ((h x).continuous.star.mul (k x).continuous_first)

end VectorD

omit [Nonempty E] in
theorem continuous_overlap (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun V => overlap (f V) (g V)) := by
  unfold overlap
  exact continuous_finsetSum _ fun x _ =>
    ((continuous_apply x).comp hf).star.mul ((continuous_apply x).comp hg)

end QuantumSwitch.Accuracy.Lower.Frame
