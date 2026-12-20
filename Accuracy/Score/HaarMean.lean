import Accuracy.Score.HaarGram
import Accuracy.Score.Threshold

/-!
# Moving the successful metric through the Haar Gram factor

No rank assumption enters. The square root of the Gram matrix commutes
with the tensor action even above the dimension, by Schur–Weyl on each
block and continuous functional calculus.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq A]

theorem block_commute (X : CMatrix (A × B)) (Y : CMatrix B)
    (h : ∀ i j, Commute (block i j X) Y) :
    Commute X ((1 : CMatrix A) ⊗ₖ Y) := by
  change X * _ = _ * X
  ext x y
  have he := congrArg (fun Z => Z x.2 y.2) (h x.1 y.1).eq
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, block, Matrix.one_apply,
    ite_mul, mul_ite] using he

variable [Fintype I] [DecidableEq I]

theorem algebra_commute {q : ℕ} {X : CMatrix (Words q I)}
    (h : X ∈ Yoshida.algebra (Yoshida.permutations I q)) (M : CMatrix I) :
    Commute X (power q M) := by
  induction h using Submodule.span_induction with
  | mem _ hY =>
    obtain ⟨g,rfl⟩ := hY
    exact Yoshida.perm_tensor_commute g M
  | zero => exact Commute.zero_left _
  | add _ _ _ _ hX hY => exact hX.add_left hY
  | smul _ _ _ hX => exact hX.smul_left _

def tensorRight (q : ℕ) (M : CMatrix I) : CMatrix (Pairs q I) :=
  (1 : CMatrix (Words q I)) ⊗ₖ power q M

theorem tensorRight_mul (q : ℕ) (M N : CMatrix I) :
    tensorRight q M * tensorRight q N = tensorRight q (M*N) := by
  rw [tensorRight, tensorRight, tensorRight, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, power_mul]

omit [Fintype I] in
theorem tensorRight_adjoint (q : ℕ) (M : CMatrix I) :
    (tensorRight q M)ᴴ = tensorRight q Mᴴ := by
  rw [tensorRight, tensorRight, conjTranspose_kronecker, conjTranspose_one, power_adjoint]

variable [Nonempty I]

theorem gram_commute (q : ℕ) (M : CMatrix I) :
    Commute (gram I q) (tensorRight q M) := by
  apply block_commute
  intro i j
  rw [gram_block]
  exact algebra_commute (Yoshida.mean_in_algebra _) M

theorem gram_root_commute (q : ℕ) (M : CMatrix I) :
    Commute (CFC.sqrt (gram I q)) (tensorRight q M) := by
  rw [CFC.sqrt_eq_cfc]
  exact (gram_commute q M).cfc_nnreal _

theorem factor_gram (q : ℕ) (S : CMatrix I) :
    tensorRight q Sᵀ * gram I q * (tensorRight q Sᵀ)ᴴ =
      CFC.sqrt (gram I q) * tensorRight q (Sᴴ*S)ᵀ * (CFC.sqrt (gram I q))ᴴ := by
  let G := CFC.sqrt (gram I q)
  have he : G * G = gram I q := CFC.sqrt_mul_sqrt_self _ (gram_nonneg _ _)
  rw [sqrt_adjoint, Matrix.transpose_mul, ← tensorRight_mul,
    ← conjTranspose_transpose_eq_transpose_conjTranspose, ← tensorRight_adjoint]
  change tensorRight q Sᵀ * gram I q * (tensorRight q Sᵀ)ᴴ =
    G * (tensorRight q Sᵀ * (tensorRight q Sᵀ)ᴴ) * G
  have h₁ : Commute G (tensorRight q Sᵀ) := gram_root_commute _ _
  have h₂ : Commute G (tensorRight q Sᵀ)ᴴ := by
    rw [tensorRight_adjoint]; exact gram_root_commute _ _
  rw [← he, ← Matrix.mul_assoc, ← h₁.eq, Matrix.mul_assoc _ G, h₂.eq]
  simp only [Matrix.mul_assoc]

def sandwich (H : Matrix B A ℂ) : CMatrix A →ₗ[ℂ] CMatrix B where
  toFun X := H * X * Hᴴ
  map_add' := by intro X Y; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intro c X; simp

def particle (q : ℕ) (S : CMatrix I) (U : Matrix.unitaryGroup I ℂ) : CMatrix (Pairs q I) :=
  monomial q (U.valᵀ * S) * (monomial q (U.valᵀ * S))ᴴ

omit [Nonempty I] in
theorem particle_eq (q : ℕ) (S : CMatrix I) (U : Matrix.unitaryGroup I ℂ) :
    particle q S U = sandwich (tensorRight q Sᵀ) (haarParticle q U) := by
  change _ = tensorRight q Sᵀ * haarParticle q U * (tensorRight q Sᵀ)ᴴ
  rw [particle, monomial_mul, conjTranspose_mul, haarParticle]
  simp only [tensorRight, Matrix.mul_assoc]

theorem particle_mean (q : ℕ) (S : CMatrix I) :
    (∫ U, particle q S U ∂unitaryHaarMeasure) =
      CFC.sqrt (gram I q) * tensorRight q (Sᴴ*S)ᵀ * (CFC.sqrt (gram I q))ᴴ := by
  let L := (sandwich (tensorRight q Sᵀ)).toContinuousLinearMap
  simp_rw [particle_eq]
  rw [← factor_gram]
  exact L.integral_comp_comm (particle_integrable _)

end QuantumSwitch.Accuracy.Score
