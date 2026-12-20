import QuantumSwitch.Stinespring.JointTest
import QIT.States.Purification.GramFactorization
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The environment freedom of a Stinespring isometry

The environment can be relabeled isometrically, including embedding into a
larger space by padding. Conversely, for a fixed channel and environment any
two dilations differ by a unitary on that environment. This argument works
even if the Kraus family is linearly dependent.
-/

namespace QuantumSwitch.Dilation

open QIT Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {T E F : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] {A : Channel T T}

/-- Stack the input-first vectorizations of the slices of an isometry as columns. -/
def frame (V : ReferenceIsometry T (T × E)) : Matrix (T × T) E ℂ :=
  Matrix.of fun p i => V.matrix (p.2, i) p.1

@[simp] theorem frame_apply (V : ReferenceIsometry T (T × E)) (p : T × T) (i : E) :
    frame V p i = V.matrix (p.2, i) p.1 := rfl

theorem frame_gram (V : ReferenceIsometry T (T × E)) :
    frame V * (frame V)ᴴ = MatrixMap.choi V.outputChannel.map := by
  rw [Wires.outputChannel_slices, MatrixMap.choi_ofKraus]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frame_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Wires.slice_apply]

theorem frame_ext {v w : Dilation A E} (h : frame v.iso = frame w.iso) : v = w := by
  apply matrix_ext
  ext ⟨y,i⟩ x
  exact congrFun (congrFun h (x,y)) i

/-- The matrix on the target is the identity. Only the environment is changed. -/
def onEnvironment (T : Type) [Fintype T] [DecidableEq T] (W : ReferenceIsometry E F) :
    ReferenceIsometry (T × E) (T × F) :=
  ReferenceIsometry.prod (⟨1, by simp⟩ : ReferenceIsometry T T) W

theorem frame_onEnvironment (V : ReferenceIsometry T (T × E)) (W : ReferenceIsometry E F) :
    frame ((onEnvironment T W).comp V) = frame V * W.matrixᵀ := by
  ext ⟨x,y⟩ j
  change (Matrix.kronecker (1 : CMatrix T) W.matrix * V.matrix) (y,j) x = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.kronecker, Matrix.one_apply, ite_mul, Matrix.mul_apply, mul_comm]

theorem onEnvironment_preserves (V : ReferenceIsometry T (T × E))
    (W : ReferenceIsometry E F) :
    ((onEnvironment T W).comp V).outputChannel = V.outputChannel := by
  have hW : W.matrixᵀ * (W.matrixᵀ)ᴴ = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply] using W.sum_mul_star i j
  apply Wires.channel_eq_of_map_eq
  apply MatrixMap.choi_inj
  rw [← frame_gram, ← frame_gram, frame_onEnvironment, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc W.matrixᵀ, hW, Matrix.one_mul]

/-- Extend, or change the basis of, the environment. -/
def embed (v : Dilation A E) (W : ReferenceIsometry E F) : Dilation A F where
  iso := (onEnvironment T W).comp v.iso
  realizes := (onEnvironment_preserves v.iso W).trans v.realizes

theorem frame_embed (v : Dilation A E) (W : ReferenceIsometry E F) :
    frame (v.embed W).iso = frame v.iso * W.matrixᵀ :=
  frame_onEnvironment _ _

/-- Every realization in an environment of at least the same dimension
can be obtained by embedding this one. -/
theorem exists_embed (v : Dilation A E) (w : Dilation A F)
    (hcard : Fintype.card E ≤ Fintype.card F) :
    ∃ W : ReferenceIsometry E F, v.embed W = w := by
  have hGram : frame v.iso * (frame v.iso)ᴴ = frame w.iso * (frame w.iso)ᴴ := by
    rw [frame_gram, frame_gram, v.realizes, w.realizes]
  obtain ⟨W,hW⟩ := ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    (frame v.iso) (frame w.iso) hGram hcard
  exact ⟨W, frame_ext ((v.frame_embed W).trans hW.symm)⟩

/-- Basis change of a fixed-size environment. -/
def rotate (v : Dilation A E) (U : Matrix.unitaryGroup E ℂ) : Dilation A E :=
  v.embed ⟨U.val, Matrix.mem_unitaryGroup_iff'.mp U.property⟩

theorem frame_rotate (v : Dilation A E) (U : Matrix.unitaryGroup E ℂ) :
    frame (v.rotate U).iso = frame v.iso * (U.val)ᵀ := frame_embed _ _

theorem rotate_rotate (v : Dilation A E) (U W : Matrix.unitaryGroup E ℂ) :
    (v.rotate U).rotate W = v.rotate (W * U) := by
  apply frame_ext
  rw [frame_rotate, frame_rotate, frame_rotate]
  change frame v.iso * U.valᵀ * W.valᵀ = frame v.iso * (W.val * U.val)ᵀ
  rw [Matrix.transpose_mul, Matrix.mul_assoc]

theorem exists_rotate (v w : Dilation A E) :
    ∃ U : Matrix.unitaryGroup E ℂ, v.rotate U = w := by
  obtain ⟨W, hW⟩ := v.exists_embed w le_rfl
  exact ⟨⟨W.matrix, Matrix.mem_unitaryGroup_iff'.mpr W.isometry⟩, hW⟩

/-- Entrywise continuity suffices for the pushforward of the Borel law. -/
@[fun_prop] theorem rotate_continuous (v : Dilation A E) : Continuous v.rotate := by
  rw [continuous_induced_rng]
  change Continuous (fun U : Matrix.unitaryGroup E ℂ => (v.rotate U).iso.matrix)
  apply _root_.continuous_matrix
  rintro ⟨y,i⟩ x
  change Continuous (fun U : Matrix.unitaryGroup E ℂ => frame (v.rotate U).iso (x,y) i)
  simp_rw [frame_rotate]
  exact (Continuous.matrix_mul continuous_const
    continuous_subtype_val.matrix_transpose).matrix_elem (x,y) i

end

end QuantumSwitch.Dilation
