import Accuracy.Score.Wirtinger.Generator
import Accuracy.Score.Wirtinger.ProductRule

/-!
# Identification of the derivative on successful column indices

The ordered words encode the right derivative along a translated
unitary. The transpose appears when the matrix acts on the column
of monomial values. The operator in Generator acts instead on their
coefficients.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {m q : ℕ} {A : CMatrix I}

def vec (M : CMatrix (Words q I)) : Matrix (Pairs q I) Unit ℂ :=
  Matrix.of fun p _ => M p.1 p.2

theorem vec_mul (X Y : CMatrix (Words q I)) :
    vec (X * Y) = ((1:CMatrix (Words q I)) ⊗ₖ Yᵀ) * vec X := by
  ext p _
  simp [vec, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_comm]

theorem translate_monomial (q : ℕ) (U X S : CMatrix I) :
    monomialD q (U*S) (U*X*S) = tensorRight q Sᵀ *
      (((1:CMatrix (Words q I)) ⊗ₖ (generator q X)ᵀ) * monomial q U) := by
  have he : (∑ t : Fin q, site (U*S) (U*X*S) t) =
      power q U * generator q X * power q S := by
    simp only [generator, Matrix.mul_sum, Matrix.sum_mul, power_site, Matrix.mul_one, site_power]
  change vec (∑ t : Fin q, site (U*S) (U*X*S) t) = _
  rw [he, vec_mul, vec_mul, power_transpose]
  rfl

theorem translate_lift (U : Orbit I) (B : CMatrix I) (ha : Aᴴ = A) (hu : IsUnit A) :
    lift (act U A) B = U.valᵀ * (A⁻¹ * B * A⁻¹) * A := by
  rw [lift_act hu, act_apply, lift_apply, ha, Matrix.mul_assoc _ (_ * _ * _),
    Matrix.mul_assoc (A⁻¹ * B), Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.mul_one]

theorem translate_ket (H : Branch I m q) (U : Orbit I) (B : CMatrix I)
    (ha : Aᴴ = A) (hu : IsUnit A) :
    ketD H (act U A) (lift (act U A) B) = H * tensorRight q Aᵀ *
      ((1:CMatrix (Words q I)) ⊗ₖ (generator q (A⁻¹ * B * A⁻¹))ᵀ) * monomial q U.valᵀ := by
  rw [ketD, translate_lift U B ha hu, act_apply, translate_monomial]
  simp only [Matrix.mul_assoc]

theorem haar_generator [Nonempty I] (q : ℕ) (ha : Aᴴ = A) :
    let k := (Fintype.card I : ℂ)
    let R := (A⁻¹)ᵀ ⊗ₖ (1:CMatrix (Words q I))
    k⁻¹ • (∑ i, ∑ j, elementary i j ⊗ₖ
      generator q (A⁻¹ * center (elementary i j) * A⁻¹)) =
      R * Young.Bell.Γ I q * R - (k^2)⁻¹ • ((1:CMatrix I) ⊗ₖ generator q (gram A)⁻¹) := by
  rw [gram, ha, Matrix.mul_inv_rev]
  exact generator_score A⁻¹ q

end QuantumSwitch.Accuracy.Score.Wirtinger
