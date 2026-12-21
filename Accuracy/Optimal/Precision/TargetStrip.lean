import Accuracy.Optimal.Precision.TargetAction

/-!
# Stripping the visible answer after the integration by parts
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

open World Film MeasureTheory Target

variable {X : Type} [Fintype X] [DecidableEq X] [NeZero k]

namespace Lens

variable (D : Lens K) (c d : Bit) (p : Pair k)

theorem image_cont (i : WireOut k K) (j : Fin k) :
    Continuous (fun w : World k K => D.image c w i j) := by
  have hu : ∃ d : Bit, c ≠ d := by fin_cases c <;> decide
  obtain ⟨d,hd⟩ := hu
  exact (D.image_moving c d ((0,0) : Pair k) hd).value _ _

def strip : Output k K X →ₗ[ℂ] Film k K (Fin k × X) :=
  Film.apply (fun w => (D.image c w)ᴴ ⊗ₖ (1 : CMatrix X))
    (fun i j => (D.image_cont c j.1 i.1).star.mul continuous_const)

variable (x y : Output k K X) (M : CMatrix X)

@[simp] theorem strip_at (w : World k K) : D.strip c x w =
    ((D.image c w)ᴴ ⊗ₖ (1 : CMatrix X)) *ᵥ x w := rfl

private theorem left_action {Y Z : Type} [Fintype Y] [Fintype Z]
    (M : Matrix Y Z ℂ) (u : Z → ℂ) (v : Y → ℂ) :
    overlap (M *ᵥ u) v = overlap u (Mᴴ *ᵥ v) := by
  rw [adjoint_pair,Matrix.conjTranspose_conjTranspose]

theorem strip_pair (w : World k K) :
    overlap ((D.bridge d c p.swap w ⊗ₖ (1 : CMatrix X)) *ᵥ x w) (latent M y w) =
      overlap (D.strip c x w) ((columnUnit p ⊗ₖ M) *ᵥ D.strip d y w) := by
  rw [latent_at,strip_at,strip_at,left_action,
    left_action,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,bridge_adjoint,
    Prod.swap_swap,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp [bridge,Matrix.mul_assoc]

def paid : ℂ :=
  (D.strip c x).duet (Film.act (columnUnit p ⊗ₖ M) (D.strip d y))

theorem paid_eq :
    (∫ w, overlap ((D.bridge d c p.swap w ⊗ₖ (1 : CMatrix X)) *ᵥ x w)
      (latent M y w) ∂law k K) = D.paid c d p x y M :=
  integral_congr_ae (Filter.Eventually.of_forall fun w => D.strip_pair c d p x y M w)

end Lens

namespace Target

variable (a : Tag K) (c d : Bit) (p : Pair k) (x y : Output k K X) (M : CMatrix X)

theorem crossing_U : crossing a 0 c d (U K) p x y M = (top a).paid c d p x y M := by
  simpa only [crossing,bridge,ite_true] using! (top a).paid_eq c d p x y M

theorem crossing_B : crossing a 0 c d (B K) p x y M = (side a).paid c d p x y M := by
  have h : B K ≠ U K := by simp [B,U]
  simpa only [crossing,bridge,ite_true,ite_eq_right h] using! (side a).paid_eq c d p x y M

theorem crossing_A : crossing a 1 c d (A K) p x y M = (back a).paid c d p x y M := by
  simpa only [crossing,bridge,ite_true,ite_eq_right (show (1:Bit) ≠ 0 by decide)] using!
    (back a).paid_eq c d p x y M

theorem crossing_T (t : Tag K) : crossing a 1 c d (T t) p x y M = 0 := by
  simp [crossing,bridge,A,T,overlap]

end Target

end QuantumSwitch.Accuracy.Optimal.Precision
