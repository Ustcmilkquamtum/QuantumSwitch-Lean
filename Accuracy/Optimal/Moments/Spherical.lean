import Accuracy.Optimal.Shared.SphereMoment
import Accuracy.Optimal.Shared.Quadrature
import Accuracy.Optimal.Moments.Wick

/-! # Finite averaging of all homogeneous operator columns -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {k n m : ℕ} [NeZero k]

namespace Column

def mixedCoeff (f g : Fin n → I) (z : I → ℂ) :=
  (∏ t, conj (z (f t))) * (∏ t, z (g t))

omit [Fintype I] in
theorem ray_full (f g : Fin n → I) (z : I → ℂ) :
    masked Finset.univ (ray z) g f = mixedCoeff f g z := by
  simp [masked,Words.tensor_entry,ray,vecMulVec,mixedCoeff,Finset.prod_mul_distrib,mul_comm]

theorem spherical_coeff [Nonempty I] (i : I) (f g : Fin n → I) :
    (∫ z, mixedCoeff f g z ∂standard I) =
      (n.factorial:ℂ) * symDimension (Fintype.card I) n *
        ∫ U, mixedCoeff f g (direction i U) ∂unitaryHaarMeasure := by
  have h := direction_integral i Finset.univ g f
  simpa only [ray_full,Finset.card_univ,Fintype.card_fin,Nat.ascFactorial_eq_factorial_mul_choose',
    Complex.real_smul,Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast,symDimension] using h

structure Average (k n : ℕ) where
  choices : Register
  prob : choices → ℝ
  value : choices → Fin k → ℂ
  positive : ∀ t, 0 ≤ prob t
  total : ∑ t, prob t = 1
  unit : ∀ t, weight (value t) = 1
  exactRule : ∀ f g : Fin n → Fin k,
    (∫ z, mixedCoeff f g z ∂standard (Fin k)) =
      (n.factorial:ℂ) * symDimension k n *
      ∑ t, (prob t:ℂ) * mixedCoeff f g (value t)

theorem existsAverage (n : ℕ) : Nonempty (Average k n) := by
  let F (d : (Fin n → Fin k) × (Fin n → Fin k)) (U : Haar.Frame (Fin k)) :=
    mixedCoeff d.1 d.2 (direction 0 U)
  have hc (d) : Continuous (F d) := by
    unfold F mixedCoeff
    fun_prop
  obtain ⟨ι,inst,w,r,hp,ht,he⟩ := finite_quadrature_family unitaryHaarMeasure hc
  classical
  refine ⟨⟨Register.of ι,w,fun t => direction 0 (r t),hp,ht,fun t => direction_unit _ _,?_⟩⟩
  intro f g
  rw [spherical_coeff 0,Fintype.card_fin]
  congr 1
  exact (show (∑ t, (w t:ℂ)*mixedCoeff f g (direction 0 (r t))) = _ by
    simpa only [F,Complex.real_smul] using he (f,g)).symm

end Column

end QuantumSwitch.Accuracy.Optimal.Moments
