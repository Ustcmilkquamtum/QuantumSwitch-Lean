import Accuracy.Optimal.Shared.Mixed.Gram

/-! # An isometric image for the quotient by null polynomial coefficients -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
open Lower Lower.Frame

variable {E I : Type} [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ} (P : Chart E n)

theorem point_form (V : Haar.Frame E) (v : P.R → ℂ) :
    star v ⬝ᵥ (P.point V *ᵥ v) = (‖P.eval v V‖^2 : ℝ) := by
  rw [Complex.ofReal_pow,← Complex.conj_mul']
  simp only [point,eval,Matrix.of_apply,Matrix.mulVec,dotProduct,Pi.star_apply,
    ← starRingEnd_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem root_iso (v : P.R → ℂ) :
    (∫ V, ‖P.eval v V‖^2 ∂unitaryHaarMeasure) = weight (CFC.sqrt P.gram *ᵥ v) := by
  have he : star v ⬝ᵥ (P.gram *ᵥ v) = (weight (CFC.sqrt P.gram *ᵥ v) : ℂ) := by
    have ha := adjoint_pair (CFC.sqrt P.gram)ᴴ v (CFC.sqrt P.gram *ᵥ v)
    rw [conjTranspose_conjTranspose,Matrix.mulVec_mulVec,
      (CFC.sqrt_nonneg P.gram).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ P.gram_nonneg,
      overlap_self] at ha
    exact ha
  rw [gram,meanMat_form P.point_int] at he
  simp only [P.point_form,integral_complex_ofReal] at he
  exact_mod_cast he

variable [Fintype I] [DecidableEq I]

def adjust (I : Type) [DecidableEq I] :=
  (1 : CMatrix I) ⊗ₖ CFC.sqrt P.gram

theorem adjust_apply (v : I × P.R → ℂ) (i : I) :
    (fun x => (P.adjust I *ᵥ v) (i,x)) =
      CFC.sqrt P.gram *ᵥ (fun x => v (i,x)) := by
  funext x
  simp [adjust,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

def realize (v : I × P.R → ℂ) (V : Haar.Frame E) (i : I) := P.eval (fun x => v (i,x)) V

theorem realize_iso (v : I × P.R → ℂ) :
    (∫ V, weight (P.realize v V) ∂unitaryHaarMeasure) = weight (P.adjust I *ᵥ v) := by
  have hi (i : I) : Integrable (fun V => ‖P.eval (fun x => v (i,x)) V‖^2) unitaryHaarMeasure :=
    (((P.eval_regular _).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [weight_prod]
  simp only [realize,weight,integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.root_iso]
  exact (congrArg weight (P.adjust_apply v i)).symm

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
