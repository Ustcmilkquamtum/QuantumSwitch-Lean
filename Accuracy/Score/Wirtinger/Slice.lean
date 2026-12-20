import Accuracy.Score.Wirtinger.Gram

/-!
# The Gaussian slice is a scaled image of the physical directions

For K satisfying Kᴴ K = C(x), the real tangent of C at a raw matrix
coordinate is the tangent of Kᴴ K along the inverse-adjoint lift,
multiplied by -pσ/2. This applies to real-differentiable responses.
-/

open Matrix QIT QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {K : CMatrix I} {x : Raw I} {p : ℝ}

def slope (I : Type) [Fintype I] [DecidableEq I] (p : ℝ) : Raw I →L[ℝ] CMatrix I :=
  (-p/2 * σ I) • ((reshape I).toContinuousLinearMap +
    (adjoint I).comp (reshape I).toContinuousLinearMap)

theorem slope_apply (p : ℝ) (x : Raw I) :
    slope I p x = (-p/2 * σ I) • (array x + (array x)ᴴ) := rfl

theorem success_affine (I : Type) [Fintype I] [DecidableEq I] (p : ℝ) :
    success (I := I) p = fun x =>
      1 - ((p:ℂ)/2) • ((3:ℂ) • (1:CMatrix I)) + slope I p x := by
  funext x
  rw [success, erasure, scaled, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, slope_apply]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul]
  push_cast
  ring

theorem success_diff (p : ℝ) (x : Raw I) :
    HasFDerivAt (success p) (slope I p) x := by
  rw [success_affine]
  exact (slope I p).hasFDerivAt.const_add _

theorem slope_entry (hk : IsUnit K) (p : ℝ) (i j : I) (z : ℂ) :
    slope I p (Pi.single (i,j) z) =
      (-p/2 * σ I) • fderiv ℝ gram K (z • lift K (elementary i j)) := by
  rw [slope_apply, ← (lift K).map_smul z (elementary i j), gram_lift_real hk]
  have he : array (Pi.single (i,j) z) = z • elementary i j := reshape_single (i,j) z
  rw [he]

theorem through_gram {F : CMatrix I → CMatrix I} (hF : DifferentiableAt ℝ F (gram K))
    (hK : gram K = success p x) (hk : IsUnit K) (i j a b : I) :
    wir (i,j) (fun y => F (success p y) a b) x =
      (σ I:ℂ) * ((-p:ℂ)/2 * D (F ∘ gram) K (lift K (elementary i j)) a b) := by
  have hF' : DifferentiableAt ℝ F (success p x) := hK ▸ hF
  have hr := (entry a b).hasFDerivAt.comp x
    (hF'.hasFDerivAt.comp x (success_diff p x))
  change wir (i,j) (entry a b ∘ F ∘ success p) x = _
  rw [wir, hr.fderiv, D_apply, (hF.hasFDerivAt.comp K (gram_diff K).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, slope_entry hk, one_smul, ← hK, map_smul,
    entry_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

theorem response_jet {F : CMatrix I → CMatrix I} (hF : DifferentiableAt ℝ F (gram K))
    (hs : Smooth (F ∘ success p)) (hK : gram K = success p x) (hk : IsUnit K) :
    Jet x (F ∘ success p) (fun i j => ((-p:ℂ)/2) • D (F ∘ gram) K (lift K (elementary i j))) where
  smooth := hs
  diff i j a b := through_gram hF hK hk i j a b

end QuantumSwitch.Accuracy.Score.Wirtinger
