import QuantumSwitch.Gaussian.Rotation
import Mathlib.Analysis.Matrix.Order

/-!
# Entrywise matrix integration

The identities below use the same scalar Gaussian probability spaces as
the Wick computations, without changing the matrix norm conventions.
-/

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder ComplexConjugate ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared

variable {Ω E F G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {A : Ω → Matrix E F ℂ}

def meanMat (μ : Measure Ω) (A : Ω → Matrix E F ℂ) : Matrix E F ℂ :=
  Matrix.of fun i j => ∫ x, A x i j ∂μ

def intMat (μ : Measure Ω) (A : Ω → Matrix E F ℂ) : Prop :=
  ∀ i j, Integrable (fun x => A x i j) μ

@[simp] theorem meanMat_apply (μ : Measure Ω) (A : Ω → Matrix E F ℂ) (i : E) (j : F) :
    meanMat μ A i j = ∫ x, A x i j ∂μ := rfl

theorem intMat.left [Fintype E] (ha : intMat μ A) (B : Matrix G E ℂ) :
    intMat μ (fun x => B * A x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun k _ => (ha k j).const_mul _

theorem intMat.right [Fintype F] (ha : intMat μ A) (B : Matrix F G ℂ) :
    intMat μ (fun x => A x * B) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun k _ => (ha i k).mul_const _

theorem meanMat_left [Fintype E] (ha : intMat μ A) (B : Matrix G E ℂ) :
    meanMat μ (fun x => B * A x) = B * meanMat μ A := by
  ext i j
  simp only [meanMat_apply,Matrix.mul_apply]
  rw [integral_finsetSum _ fun k _ => (ha k j).const_mul _]
  simp only [integral_const_mul]

theorem meanMat_right [Fintype F] (ha : intMat μ A) (B : Matrix F G ℂ) :
    meanMat μ (fun x => A x * B) = meanMat μ A * B := by
  ext i j
  simp only [meanMat_apply,Matrix.mul_apply]
  rw [integral_finsetSum _ fun k _ => (ha i k).mul_const _]
  simp only [integral_mul_const]

theorem meanMat_adjoint (μ : Measure Ω) (A : Ω → Matrix E F ℂ) :
    meanMat μ (fun x => (A x)ᴴ) = (meanMat μ A)ᴴ := by
  ext i j
  simp [meanMat,integral_conj]

theorem intMat.form [Fintype E] [Fintype F] (ha : intMat μ A) (u : E → ℂ) (v : F → ℂ) :
    Integrable (fun x => star u ⬝ᵥ (A x *ᵥ v)) μ := by
  simp only [dotProduct,mulVec]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (ha i j).mul_const (v j)).const_mul _

theorem meanMat_form [Fintype E] [Fintype F] (ha : intMat μ A) (u : E → ℂ) (v : F → ℂ) :
    star u ⬝ᵥ (meanMat μ A *ᵥ v) = ∫ x, star u ⬝ᵥ (A x *ᵥ v) ∂μ := by
  simp only [mulVec,dotProduct,meanMat_apply]
  rw [integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (ha i j).mul_const (v j)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_finsetSum _ fun j _ => (ha i j).mul_const _]
  simp only [integral_mul_const]

theorem meanMat_nonneg [Fintype E] [DecidableEq E] {A : Ω → Matrix E E ℂ}
    (ha : intMat μ A) (hp : ∀ x, 0 ≤ A x) : 0 ≤ meanMat μ A := by
  have hh : (meanMat μ A)ᴴ = meanMat μ A := by
    rw [← meanMat_adjoint]
    simp_rw [fun x => (hp x).posSemidef.isHermitian.eq]
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro u
  rw [meanMat_form ha]
  exact integral_nonneg fun x => (hp x).posSemidef.dotProduct_mulVec_nonneg u

open Gaussian

theorem gaussian_integrable_iff {I : Type} [Fintype I] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : (I → ℂ) → V) :
    Integrable f (standard I) ↔ Integrable (fun x => density x • f x) := by
  rw [standard_density,integrable_withDensity_iff_integrable_smul'
    density_continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le]

theorem gaussian_integral_pos {I : Type} [Fintype I] {f : (I → ℂ) → ℝ}
    (hc : Continuous f) (hi : Integrable f (standard I)) (hp : 0 ≤ f) {x : I → ℂ}
    (hx : 0 < f x) : 0 < ∫ y, f y ∂standard I := by
  rw [standard_integral]
  exact integral_pos_of_integrable_nonneg_nonzero
    (density_continuous.smul hc) ((gaussian_integrable_iff f).mp hi)
    (fun y => mul_nonneg (density_pos y).le (hp y)) (mul_pos (density_pos x) hx).ne'

theorem meanMat_posDef_gaussian {I : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {A : (I → ℂ) → Matrix E E ℂ}
    (ha : intMat (standard I) A) (hc : ∀ i j, Continuous (fun x => A x i j))
    (hp : ∀ x, 0 ≤ A x) {x : I → ℂ} (hx : A x = 1) :
    (meanMat (standard I) A).PosDef := by
  have hs := (meanMat_nonneg ha hp).posSemidef
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hs.isHermitian
  intro u hu
  have hn := hs.dotProduct_mulVec_nonneg u
  refine lt_of_le_of_ne hn ?_
  intro hz
  have hh : 0 < ∫ y, (star u ⬝ᵥ (A y *ᵥ u)).re ∂standard I := by
    apply gaussian_integral_pos _ (ha.form u u).re _ (x := x)
    · rw [hx,one_mulVec]
      exact (Complex.lt_def.mp (dotProduct_star_self_pos_iff.mpr hu)).1
    · simp only [mulVec,dotProduct]
      apply Complex.continuous_re.comp
      apply continuous_finsetSum
      intro i _
      exact continuous_const.mul (continuous_finsetSum _ fun j _ => (hc i j).mul continuous_const)
    · intro y
      exact (Complex.le_def.mp ((hp y).posSemidef.dotProduct_mulVec_nonneg u)).1
  change 0 < ∫ y, RCLike.re (star u ⬝ᵥ (A y *ᵥ u)) ∂standard I at hh
  rw [integral_re (ha.form u u),← meanMat_form ha,← hz] at hh
  exact lt_irrefl _ hh

end QuantumSwitch.Accuracy.Optimal.Shared
