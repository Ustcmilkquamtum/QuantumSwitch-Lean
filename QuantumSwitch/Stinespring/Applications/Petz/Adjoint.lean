import QuantumSwitch.Channels.Code
import QuantumSwitch.Stinespring.JointTest
import QIT.States.MaximallyMixed

/-!
# The observable adjoint and the selected outcome of a reversed extension

The adjoint is determined by trace duality. A supplied Stinespring
isometry yields its matrix elements without a Kraus basis choice.
Initializing the environment maximally mixed and selecting the original
ancilla after reversal gives a trace-nonincreasing map.
-/

namespace QuantumSwitch.Petz

open QIT Matrix Wires
open scoped MatrixOrder ComplexOrder Kronecker

noncomputable section

variable {T E F : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] {A : Channel T T}

def adjoint (A : Channel T T) (Y : CMatrix T) : CMatrix T :=
  MatrixMap.krausAdjoint A.kraus Y

theorem duality (A : Channel T T) (X Y : CMatrix T) :
    (A.map X * Y).trace = (X * adjoint A Y).trace := by
  rw [A.map_eq_ofKraus]
  exact MatrixMap.ofKraus_trace_duality _ _ _

omit [DecidableEq T] in
theorem trace_ext {Y Z : CMatrix T} (he : ∀ X : CMatrix T, (X * Y).trace = (X * Z).trace) :
    Y = Z := by
  classical
  ext i j
  simpa only [Matrix.trace_single_mul, one_smul] using he (Matrix.single j i 1)

omit [DecidableEq E] in
theorem adjoint_kraus {K : E → CMatrix T} (h : A.map = MatrixMap.ofKraus K)
    (Y : CMatrix T) : adjoint A Y = MatrixMap.krausAdjoint K Y := by
  apply trace_ext
  intro X
  rw [← duality, h, MatrixMap.ofKraus_trace_duality]

theorem adjoint_dilation (v : Dilation A E) (Y : CMatrix T) :
    adjoint A Y = v.iso.matrixᴴ * (Y ⊗ₖ (1 : CMatrix E)) * v.iso.matrix := by
  have h : A.map = MatrixMap.ofKraus (slice v.iso.matrix) := by
    exact (congrArg Channel.map v.realizes.symm).trans (outputChannel_slices v.iso)
  rw [adjoint_kraus h, MatrixMap.krausAdjoint_eq_stinespring]
  rfl

theorem adjoint_extension (v : Dilation A E)
    (U : ReferenceIsometry (T × F) (T × E)) (G : ReferenceIsometry T (T × F))
    (h : U.matrix * G.matrix = v.iso.matrix) (Y : CMatrix T) :
    adjoint A Y =
      G.matrixᴴ * (U.matrixᴴ * (Y ⊗ₖ (1 : CMatrix E)) * U.matrix) * G.matrix := by
  rw [adjoint_dilation v, ← h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable [Nonempty E]

def selected (U : ReferenceIsometry (T × F) (T × E)) (G : ReferenceIsometry T (T × F))
    (Y : CMatrix T) : CMatrix T :=
  G.matrixᴴ * (U.matrixᴴ * (Y ⊗ₖ (State.maximallyMixed E).matrix) * U.matrix) * G.matrix

theorem selected_eq (v : Dilation A E)
    (U : ReferenceIsometry (T × F) (T × E)) (G : ReferenceIsometry T (T × F))
    (h : U.matrix * G.matrix = v.iso.matrix) (Y : CMatrix T) :
    selected U G Y = (Fintype.card E : ℂ)⁻¹ • adjoint A Y := by
  rw [adjoint_extension v U G h, selected, State.maximallyMixed_matrix,
    Complex.ofReal_inv, Complex.ofReal_natCast, Matrix.kronecker_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem selected_tni (v : Dilation A E)
    (U : ReferenceIsometry (T × F) (T × E)) (G : ReferenceIsometry T (T × F))
    (h : U.matrix * G.matrix = v.iso.matrix) {Y : CMatrix T} (hY : Y.PosSemidef) :
    (selected U G Y).PosSemidef ∧ (selected U G Y).trace ≤ Y.trace := by
  let X := Y ⊗ₖ (State.maximallyMixed E).matrix
  have hX : X.PosSemidef := hY.kronecker (State.maximallyMixed E).pos
  have he : selected U G Y = Code.compress v.iso X := by
    rw [Code.compress_apply, ← h, Matrix.conjTranspose_mul, selected]
    simp only [X, Matrix.mul_assoc]
  rw [he]
  refine ⟨?_,?_⟩
  · rw [Code.compress_apply]
    exact hX.conjTranspose_mul_mul_same _
  have hp : 0 ≤ (Code.outside v.iso X).trace := by
    rw [Code.outside_apply]
    simpa only [Code.perp_adjoint] using (hX.mul_mul_conjTranspose_same (Code.perp v.iso)).trace_nonneg
  have ht : X.trace = Y.trace := by
    unfold X
    rw [Matrix.trace_kronecker, State.trace_eq_one, mul_one]
  exact (le_add_of_nonneg_right hp).trans_eq ((Code.total v.iso X).trans ht)

end

end QuantumSwitch.Petz
