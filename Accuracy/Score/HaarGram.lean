import Accuracy.Score.Powers
import QuantumSwitch.Stinespring.Yoshida.Twirl

/-!
# The Gram matrix of homogeneous unitary monomials

We use K = Uᵀ √C, so that the Haar action on column indices becomes
a left action. Transposing U merely parametrizes the same set of valid
physical queries. The (a,b) block of the Gram matrix is exactly the
Yoshida twirl of the matrix unit (a,b) on words.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I A B : Type}

abbrev Pairs (q : ℕ) (I : Type) := Words q I × Words q I

def monomial (q : ℕ) (K : CMatrix I) : Matrix (Pairs q I) Unit ℂ :=
  Matrix.of fun ij _ => power q K ij.1 ij.2

def block (i j : A) (X : CMatrix (A × B)) : CMatrix B :=
  X.submatrix (Prod.mk i) (Prod.mk j)

def blockMap (i j : A) : CMatrix (A × B) →ₗ[ℂ] CMatrix B where
  toFun := block i j
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

variable [Fintype I] [DecidableEq I]

theorem monomial_mul (q : ℕ) (K M : CMatrix I) :
    monomial q (K * M) =
      ((1 : CMatrix (Words q I)) ⊗ₖ power q Mᵀ) * monomial q K := by
  ext p _
  simp [monomial, ← power_mul, ← power_transpose, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_comm]

def haarParticle (q : ℕ) (U : Matrix.unitaryGroup I ℂ) : CMatrix (Pairs q I) :=
  monomial q U.valᵀ * (monomial q U.valᵀ)ᴴ

theorem monomial_continuous (q : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => monomial q U.valᵀ) := by
  apply continuous_matrix
  intro ij _
  change Continuous (fun U : Matrix.unitaryGroup I ℂ =>
    (Yoshida.parallelUnitary q U).val ij.2 ij.1)
  exact (Yoshida.parallel_continuous q).matrix_elem _ _

theorem particle_continuous (q : ℕ) :
    Continuous (haarParticle (I := I) q) :=
  (monomial_continuous q).matrix_mul (monomial_continuous q).matrix_conjTranspose

theorem particle_block (q : ℕ) (U : Matrix.unitaryGroup I ℂ) (i j : Words q I) :
    block i j (haarParticle q U) = Yoshida.orbit (Matrix.single i j 1) U := by
  ext a b
  change (monomial q U.valᵀ * (monomial q U.valᵀ)ᴴ) (i,a) (j,b) = _
  simp [Yoshida.orbit, Yoshida.parallelUnitary, monomial, power, Matrix.conjTranspose_apply,
    Matrix.single_apply, Matrix.mul_apply, ite_and, ite_mul, mul_ite]

variable [Nonempty I]

def gram (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (q : ℕ) : CMatrix (Pairs q I) :=
  ∫ U : Matrix.unitaryGroup I ℂ, haarParticle q U ∂unitaryHaarMeasure

theorem particle_integrable (q : ℕ) :
    Integrable (haarParticle (I := I) q) unitaryHaarMeasure :=
  (particle_continuous q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem gram_nonneg (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (q : ℕ) :
    0 ≤ gram I q :=
  integral_nonneg fun _ => (posSemidef_self_mul_conjTranspose _).nonneg

theorem gram_block (q : ℕ) (i j : Words q I) :
    block i j (gram I q) = Yoshida.mean (Matrix.single i j 1) := by
  let L := (blockMap (B := Words q I) i j).toContinuousLinearMap
  change L (∫ U : Matrix.unitaryGroup I ℂ, haarParticle q U ∂unitaryHaarMeasure) = _
  rw [← L.integral_comp_comm (particle_integrable q)]
  change (∫ U : Matrix.unitaryGroup I ℂ, block i j (haarParticle q U) ∂unitaryHaarMeasure) = _
  simp_rw [particle_block]
  rfl

end QuantumSwitch.Accuracy.Score
