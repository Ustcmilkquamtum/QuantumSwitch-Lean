import Accuracy.Optimal.Shared.Mean
import QuantumSwitch.Gaussian.Wishart
import QuantumSwitch.Young.Tensor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The collective Gaussian isometry on tensor words

The sample coordinate x (a,i) denotes the entry Zᵢₐ, so array x is Zᵀ.
The normalizing matrix is a weighted sum of site permutations by Wick's
formula. In particular its inverse square root intertwines every common
matrix power, including nonunitary right translations.
-/

open Equiv Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {T : Type} [Fintype T]

def wordPower (n : ℕ) (A : CMatrix T) : CMatrix (Words n T) :=
  Words.tensor (fun _ : Fin n => A)

theorem wordPower_mul (n : ℕ) (A B : CMatrix T) :
    wordPower n (A * B) = wordPower n A * wordPower n B := (Words.tensor_mul _ _).symm

omit [Fintype T] in
theorem wordPower_adjoint (n : ℕ) (A : CMatrix T) :
    (wordPower n A)ᴴ = wordPower n Aᴴ := Words.tensor_adjoint _

omit [Fintype T] in
theorem wordPower_one [DecidableEq T] (n : ℕ) : wordPower n (1 : CMatrix T) = 1 :=
  Words.tensor_one n T

def collectiveK (x : T × T → ℂ) : CMatrix T := (array x)ᴴ * array x

theorem collectiveK_pos [DecidableEq T] (x : T × T → ℂ) :
    0 ≤ collectiveK x := (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

theorem collectiveK_entry (x : T × T → ℂ) (i j : T) :
    collectiveK x i j = ∑ a, conj (x (a,i)) * x (a,j) := rfl

theorem rawGram (n : ℕ) (x : T × T → ℂ) :
    (wordPower n (array x))ᴴ * wordPower n (array x) = wordPower n (collectiveK x) := by
  rw [wordPower_adjoint,← wordPower_mul]
  rfl

theorem rawGram_entry {n : ℕ} (x : T × T → ℂ) (i j : Words n T) :
    wordPower n (collectiveK x) i j =
       ∑ a : Words n T, ∏ t, conj (x (a t,i t)) * x (a t,j t) := by
  simp only [wordPower,Words.tensor_entry,collectiveK_entry]
  rw [Fintype.prod_sum]

theorem rawGram_int (n : ℕ) :
    intMat (standard (T × T)) (fun x => wordPower n (collectiveK x)) := by
  intro i j
  simp_rw [rawGram_entry]
  exact integrable_finsetSum _ fun a _ =>
    word_integrable' (fun t => (a t,i t)) (fun t => (a t,j t))

def collectiveB (T : Type) [Fintype T] (n : ℕ) : CMatrix (Words n T) :=
  meanMat (standard (T × T)) fun x => wordPower n (collectiveK x)

variable [DecidableEq T]

theorem collectiveB_posDef (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    (collectiveB T n).PosDef := by
  apply meanMat_posDef_gaussian (rawGram_int n) _ _ (x := entries (1 : CMatrix T))
  · rw [collectiveK,array_entries,conjTranspose_one,Matrix.one_mul,wordPower_one]
  · intro i j
    simp only [rawGram_entry]
    fun_prop
  · intro x
    rw [← rawGram]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

theorem collectiveB_wick (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    collectiveB T n =
         ∑ σ : Perm (Fin n), (Fintype.card T : ℂ)^cycles σ • wires T n σ⁻¹ := by
  ext i j
  rw [collectiveB,meanMat_apply]
  simp_rw [rawGram_entry]
  rw [integral_finsetSum _ fun a _ =>
    word_integrable' (fun t => (a t,i t)) (fun t => (a t,j t))]
  simp_rw [wick_term,weight_pair]
  rw [Finset.sum_comm,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_mul,colors,Matrix.smul_apply,smul_eq_mul,wires_apply,weight_ite]
  rw [show (σ⁻¹ : Perm (Fin n)).symm = σ from inv_inv σ]
  simp [funext_iff]

theorem collectiveB_commute (n : ℕ) (A : CMatrix T) :
    Commute (collectiveB T n) (wordPower n A) := by
  unfold Commute SemiconjBy
  rw [collectiveB_wick,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg _ (Yoshida.perm_tensor_commute σ⁻¹ A)

section Normalize

variable {E : Type} [Fintype E] [DecidableEq E] {A B : CMatrix E}

theorem commute_inv_left (ha : IsUnit A) (hc : Commute A B) : Commute A⁻¹ B := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp ha
  unfold Commute SemiconjBy
  calc
    A⁻¹ * B = A⁻¹ * (B * A) * A⁻¹ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hd,Matrix.mul_one]
    _ = B * A⁻¹ := by rw [← hc.eq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul]

def invRoot (A : CMatrix E) : CMatrix E := CFC.sqrt A⁻¹

theorem invRoot_adjoint (A : CMatrix E) : (invRoot A)ᴴ = invRoot A :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq

theorem invRoot_commute (ha : IsUnit A) (hc : Commute A B) : Commute (invRoot A) B :=
  (commute_inv_left ha hc).cfcₙ_nnreal NNReal.sqrt

theorem invRoot_normalize (ha : A.PosDef) : invRoot A * A * invRoot A = 1 := by
  rw [(invRoot_commute ha.isUnit (Commute.refl A)).eq,Matrix.mul_assoc]
  rw [invRoot,CFC.sqrt_mul_sqrt_self _ ha.inv.posSemidef.nonneg,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit)]

end Normalize

def collectiveIso (n : ℕ) (x : T × T → ℂ) : CMatrix (Words n T) :=
  wordPower n (array x) * invRoot (collectiveB T n)

theorem collectiveIso_intertwine (n : ℕ) (x : T × T → ℂ) (A : CMatrix T) :
    collectiveIso n (entries (array x * A)) = collectiveIso n x * wordPower n A := by
  rw [collectiveIso,collectiveIso,array_entries,wordPower_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,(invRoot_commute (collectiveB_posDef T n).isUnit (collectiveB_commute n A)).eq]

theorem collectiveIso_gram (n : ℕ) (x : T × T → ℂ) :
    (collectiveIso n x)ᴴ * collectiveIso n x =
       invRoot (collectiveB T n) * wordPower n (collectiveK x) * invRoot (collectiveB T n) := by
  rw [collectiveIso,conjTranspose_mul,invRoot_adjoint,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (wordPower n (array x)),rawGram]

theorem collectiveIso_int (n : ℕ) :
    intMat (standard (T × T)) (fun x => (collectiveIso n x)ᴴ * collectiveIso n x) := by
  simp_rw [collectiveIso_gram]
  exact ((rawGram_int n).left _).right _

theorem collectiveIso_isometry (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    meanMat (standard (T × T)) (fun x => (collectiveIso n x)ᴴ * collectiveIso n x) = 1 := by
  simp_rw [collectiveIso_gram]
  rw [meanMat_right ((rawGram_int n).left _),meanMat_left (rawGram_int n)]
  exact invRoot_normalize (collectiveB_posDef T n)

end QuantumSwitch.Accuracy.Optimal.Shared
