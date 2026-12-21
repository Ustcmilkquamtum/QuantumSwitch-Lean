import Accuracy.Optimal.Precision.Motion
import Accuracy.Optimal.Precision.Bright

/-!
# One public frame coordinate and its action on a visible stage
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

namespace World

def U (K : ℕ) : Label K := none
def A (K : ℕ) : Label K := some (.inl 0)
def B (K : ℕ) : Label K := some (.inl 1)
def T (a : Tag K) : Label K := some (.inr a)

namespace Motion

variable [NeZero k] (l : Label K) (c d : Bit) (p : Pair k)

theorem still {f : World k K → ℂ} (hc : Continuous f)
    (he : ∀ w V, f (update w l V) = f w) :
    Motion l c d p f (fun _ => 0) (fun _ => 0) := by
  refine ⟨hc,continuous_const,continuous_const,fun w => ?_⟩
  simp only [he]
  exact Haar.HasD.const _ _ _

theorem entry (i j : Data k) :
    Motion l c d p (fun w => (w l).val i j)
      (fun w => if (d,p.2) = j then (w l).val i (c,p.1) else 0)
      (fun w => if (c,p.1) = j then (w l).val i (d,p.2) else 0) := by
  have h (b r : Data k) : Continuous (fun w : World k K =>
      if b = j then (w l).val i r else 0) := by
    by_cases he : b = j <;> simp only [he,ite_true,ite_false] <;>
      first | exact cont_entry _ _ _ | exact continuous_const
  refine ⟨cont_entry _ _ _,h _ _,h _ _,fun w => ?_⟩
  simp only [update_self]
  exact Haar.HasD.entry _ _ _ _

theorem axis (a : Tag K) (s : Fin 4) (b : Bit) (i : Fin k) (y : Port k K) :
    Motion l c d p (fun w => Precision.axis a s (w l) b i y)
      (fun w => if (d,p.2) = (b,i) then Precision.axis a s (w l) c p.1 y else 0)
      (fun w => if (c,p.1) = (b,i) then Precision.axis a s (w l) d p.2 y else 0) := by
  by_cases h : y.1 = a ∧ y.2.1 = s
  · simp only [Precision.axis,embed,ite_eq_left h]
    exact entry _ _ _ _ _ _
  · simp only [Precision.axis,embed,ite_eq_right h,ite_self]
    exact const _ _ _ _ _

theorem beam (a : Tag K) (s : Fin 4) (b : Bit) (y : Port k K) (v : Fin k → ℂ) :
    Motion l c d p
      (fun w => bell k * ∑ i, Precision.axis a s (w l) b i y * v i)
      (fun w => if d = b then bell k * (Precision.axis a s (w l) c p.1 y * v p.2) else 0)
      (fun w => if c = b then bell k * (Precision.axis a s (w l) d p.2 y * v p.1) else 0) := by
  refine ((sum Finset.univ (fun i _ => (axis l c d p a s b i y).mul_const (v i))).const_mul
    (bell k)).congr ?_ ?_
  · intro w; by_cases h : d = b <;> simp [h,ite_mul]
  · intro w; by_cases h : c = b <;> simp [h,ite_mul]

end Motion

end World

end QuantumSwitch.Accuracy.Optimal.Precision
