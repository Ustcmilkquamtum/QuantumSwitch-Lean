import Accuracy.Optimal.Shared.MarkedSum
import Accuracy.Optimal.Shared.ProgramEnvelope
import Accuracy.Optimal.Moments.Shear

/-! # A compressed off-diagonal block acts on the derivative row -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Lower Lower.Frame Moments

theorem transpose_norm_psd {T : Type} [Fintype T] [DecidableEq T]
    {Z : CMatrix T} (hz : 0 ≤ Z) : ‖Zᵀ‖ ≤ ‖Z‖ := by
  have he : Z ≤ ‖Z‖ • (1 : CMatrix T) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _) hz).mp le_rfl
  have ht := (Matrix.le_iff.mp he).transpose
  rw [transpose_sub,transpose_smul,transpose_one] at ht
  exact Young.norm_of_pos_le hz.posSemidef.transpose (norm_nonneg _) (Matrix.le_iff.mpr ht)

variable {k : ℕ}

def rowLeft (c : Bit) (p : Pair k) : Data k := (c,p.1)
def rowRight (e : Bit) (p : Pair k) : Data k := (e,p.2)

def rowFilter (A B : CMatrix (Fin k)) (p : Pair k) : CMatrix (Fin k) :=
  A * Matrix.single p.1 p.2 1 * B

def rowBlock (c e : Bit) (Z : CMatrix (Data k)) : CMatrix (Fin k) :=
  Zᵀ.submatrix (Prod.mk c) (Prod.mk e)

theorem rowBlock_inc (c e : Bit) (Z : CMatrix (Data k)) :
    rowBlock c e Z = (inc k c)ᴴ * Zᵀ * inc k e := by
  ext i j
  simp [rowBlock,inc,Matrix.mul_apply,mul_ite,ite_mul]

theorem rowBlock_sum (c e : Bit) (Z : CMatrix (Data k)) :
    ∑ p : Pair k, Z (rowRight e p) (rowLeft c p) • Matrix.single p.1 p.2 (1 : ℂ) =
      rowBlock c e Z := by
  ext i j
  simp [rowLeft,rowRight,Matrix.sum_apply,Matrix.single_apply,
    Fintype.sum_prod_type,rowBlock,ite_and]

theorem rowBlock_symbol (c e : Bit) (A B : CMatrix (Fin k)) (x : Data k × Data k → ℂ) :
    Layers.symbolSum (rowLeft c) (rowRight e) (rowFilter A B) x =
      A * rowBlock c e (collectiveK x) * B := by
  rw [← rowBlock_sum,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Layers.symbolSum,rowFilter,Matrix.mul_smul,Matrix.smul_mul]

theorem rowBlock_compressed (c e : Bit) (Z : CMatrix (Data k)) (Q : Bit → CMatrix (Fin k)) :
    rowBlock c e (blocks Q * Z * blocks Q) =
      (Q c)ᵀ * rowBlock c e Z * (Q e)ᵀ := by
  ext i j
  simp only [rowBlock,submatrix_apply,transpose_apply,blocks,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.of_apply,ite_mul,mul_ite,mul_zero,zero_mul]
  simp [Finset.sum_ite_irrel,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem rowBlock_norm [NeZero k] (c e : Bit) {Z : CMatrix (Data k)} (hz : 0 ≤ Z) :
    ‖rowBlock c e Z‖ ≤ ‖Z‖ := by
  rw [rowBlock_inc]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [inc_norm,mul_one]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose,inc_norm,one_mul]
  exact transpose_norm_psd hz

theorem compressed_row_norm [NeZero k] (c e : Bit)
    {Z : CMatrix (Data k)} (hz : 0 ≤ Z)
    {Q X : Bit → CMatrix (Fin k)} (hq : ∀ g, IsStarProjection (Q g))
    (hx : ∀ g, IsStarProjection (X g)) (hs : ∀ g, (Q g)ᵀ * X g = X g) :
    ‖X c * rowBlock c e Z * X e‖ ≤ ‖blocks Q * Z * blocks Q‖ := by
  have ht := congrArg Matrix.conjTranspose (hs c)
  rw [conjTranspose_mul,show (X c)ᴴ = X c from (hx c).isSelfAdjoint,
    conjTranspose_transpose_eq_transpose_conjTranspose,
    show (Q c)ᴴ = Q c from (hq c).isSelfAdjoint] at ht
  have he : X c * rowBlock c e (blocks Q * Z * blocks Q) * X e =
      X c * rowBlock c e Z * X e := by
    rw [rowBlock_compressed,← Matrix.mul_assoc,← Matrix.mul_assoc,ht,
      Matrix.mul_assoc _ (Q e)ᵀ,hs e]
  have hp := hz.posSemidef.conjTranspose_mul_mul_same (blocks Q)
  rw [show (blocks Q)ᴴ = blocks Q from (blocks_proj hq).isSelfAdjoint] at hp
  rw [← he]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (hx e).norm_le).trans ?_
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (hx c).norm_le).trans
    (rowBlock_norm c e hp.nonneg)

end QuantumSwitch.Accuracy.Optimal.Shared
