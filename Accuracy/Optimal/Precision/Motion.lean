import Accuracy.Optimal.Precision.Refresh

/-!
# Right derivatives in one coordinate of the product of public frames

The two displayed derivatives correspond to an elementary matrix and
its adjoint. The values and the two derivative functions are continuous
on the whole product, which permits the subsequent Haar exchanges.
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
open MeasureTheory

namespace World

structure Motion [NeZero k] (l : Label K) (c d : Bit) (p : Pair k)
    (f u v : World k K → ℂ) : Prop where
  value : Continuous f
  forward : Continuous u
  reverse : Continuous v
  localD : ∀ w : World k K, Haar.HasD (c,p.1) (d,p.2)
    (fun V => f (update w l V)) (fun V => u (update w l V)) (fun V => v (update w l V))

namespace Motion

variable [NeZero k] {l : Label K} {c d : Bit} {p : Pair k}
  {f u v g a b : World k K → ℂ}

theorem congr (h : Motion l c d p f u v) (hu : ∀ w, u w = a w) (hv : ∀ w, v w = b w) :
    Motion l c d p f a b := by rwa [← funext hu,← funext hv]

theorem swap (h : Motion l c d p f u v) : Motion l d c p.swap f v u :=
  ⟨h.value,h.reverse,h.forward,fun w => (h.localD w).reverse⟩

theorem const (l : Label K) (c d : Bit) (p : Pair k) (z : ℂ) :
    Motion l c d p (fun _ => z) (fun _ => 0) (fun _ => 0) :=
  ⟨continuous_const,continuous_const,continuous_const,fun _ => Haar.HasD.const _ _ _⟩

theorem add (h : Motion l c d p f u v) (t : Motion l c d p g a b) :
    Motion l c d p (fun w => f w + g w) (fun w => u w + a w) (fun w => v w + b w) :=
  ⟨h.value.add t.value,h.forward.add t.forward,h.reverse.add t.reverse,
    fun w => (h.localD w).add (t.localD w)⟩

theorem mul (h : Motion l c d p f u v) (t : Motion l c d p g a b) :
    Motion l c d p (fun w => f w * g w)
      (fun w => u w * g w + f w * a w) (fun w => v w * g w + f w * b w) :=
  ⟨h.value.mul t.value,(h.forward.mul t.value).add (h.value.mul t.forward),
    (h.reverse.mul t.value).add (h.value.mul t.reverse),fun w => (h.localD w).mul (t.localD w)⟩

theorem const_mul (h : Motion l c d p f u v) (z : ℂ) :
    Motion l c d p (fun w => z * f w) (fun w => z * u w) (fun w => z * v w) :=
  ⟨continuous_const.mul h.value,continuous_const.mul h.forward,continuous_const.mul h.reverse,
    fun w => (h.localD w).const_mul z⟩

theorem mul_const (h : Motion l c d p f u v) (z : ℂ) :
    Motion l c d p (fun w => f w * z) (fun w => u w * z) (fun w => v w * z) :=
  ⟨h.value.mul continuous_const,h.forward.mul continuous_const,h.reverse.mul continuous_const,
    fun w => (h.localD w).mul_const z⟩

theorem «conj» (h : Motion l c d p f u v) :
    Motion l c d p (fun w => conj (f w)) (fun w => -conj (v w)) (fun w => -conj (u w)) :=
  ⟨h.value.star,h.reverse.star.neg,h.forward.star.neg,fun w => (h.localD w).conj⟩

theorem sum {I : Type} (s : Finset I) {F U V : I → World k K → ℂ}
    (h : ∀ i ∈ s, Motion l c d p (F i) (U i) (V i)) :
    Motion l c d p (fun w => ∑ i ∈ s, F i w) (fun w => ∑ i ∈ s, U i w)
      (fun w => ∑ i ∈ s, V i w) :=
  ⟨continuous_finsetSum _ (fun i hi => (h i hi).value),
    continuous_finsetSum _ (fun i hi => (h i hi).forward),
    continuous_finsetSum _ (fun i hi => (h i hi).reverse),
    fun w => Haar.HasD.sum _ (fun i hi => (h i hi).localD w)⟩

theorem adjoint (h : Motion l c d p f u v) (t : Motion l c d p g a b) :
    (∫ w, conj (f w) * a w ∂law k K) = ∫ w, conj (v w) * g w ∂law k K := by
  have hf : Continuous (fun w => conj (f w) * a w) := h.value.star.mul t.forward
  have hg : Continuous (fun w => conj (v w) * g w) := h.reverse.star.mul t.value
  rw [integrate_at l (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integrate_at l (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
    (h.localD w).integration_by_parts (t.localD w))

end Motion

end World

end QuantumSwitch.Accuracy.Optimal.Precision
