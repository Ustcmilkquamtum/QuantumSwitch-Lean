import QuantumSwitch.Stinespring.Applications.Counting.Detector
import QuantumSwitch.Channels.WireMaps

/-!
# Coherent feedback with an arbitrary reference

The complete reference-system-environment output contains all pairs of
Kraus labels. Tracing the environment leaves exactly the referenced
ordinary channel. No assumption of separability is needed.
-/

namespace QuantumSwitch.Shannon

open QIT Matrix Wires
open scoped Kronecker

noncomputable section

variable {T E R : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype R] [DecidableEq R] {A : Channel T T} (v : Dilation A E)

def feedback (R : Type) [Fintype R] [DecidableEq R] :
    Channel (R × T) ((R × T) × E) :=
  (Channel.reindex (Equiv.prodAssoc R T E).symm).comp
    ((Channel.idChannel R).prod (Channel.ofReferenceIsometry v.iso))

theorem feedback_entry (X : CMatrix (R × T)) (r s : R) (x y : T) (i j : E) :
    (feedback v R).map X ((r,x),i) ((s,y),j) =
      (v.iso.matrix * X.submatrix (Prod.mk r) (Prod.mk s) * v.iso.matrixᴴ) (x,i) (y,j) := by
  rw [feedback, Wires.comp_map, reindex_map]
  change MatrixMap.kron (Channel.idChannel R).map (MatrixMap.ofReferenceIsometry v.iso) X
    (r,x,i) (s,y,j) = _
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  exact congrFun (congrFun (MatrixMap.ofReferenceIsometry_apply v.iso
    (X.submatrix (Prod.mk r) (Prod.mk s))) (x,i)) (y,j)

theorem block_entry (X : CMatrix (R × T)) (r s : R) (x y : T) (i j : E) :
    (((1 : CMatrix R) ⊗ₖ Counting.kraus v i) * X *
      ((1 : CMatrix R) ⊗ₖ Counting.kraus v j)ᴴ) (r,x) (s,y) =
      (feedback v R).map X ((r,x),i) ((s,y),j) := by
  rw [feedback_entry, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp [Counting.kraus, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_irrel]

theorem coherent (X : CMatrix (R × T)) :
    (feedback v R).map X =
      ∑ i, ∑ j, (((1 : CMatrix R) ⊗ₖ Counting.kraus v i) * X *
        ((1 : CMatrix R) ⊗ₖ Counting.kraus v j)ᴴ) ⊗ₖ Matrix.single i j (1 : ℂ) := by
  ext ⟨⟨r,x⟩,i⟩ ⟨⟨s,y⟩,j⟩
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_irrel,
    block_entry]

theorem marginal (X : CMatrix (R × T)) :
    partialTraceB ((feedback v R).map X) = ((Channel.idChannel R).prod A).map X := by
  ext ⟨r,x⟩ ⟨s,y⟩
  change (∑ i, (feedback v R).map X ((r,x),i) ((s,y),i)) =
    MatrixMap.kron (Channel.idChannel R).map A.map X (r,x) (s,y)
  simp_rw [feedback_entry]
  rw [MatrixMap.kron_idChannel_left_apply_slice, ← congrArg Channel.map v.realizes]
  exact congrFun (congrFun (v.iso.outputChannel_map
    (X.submatrix (Prod.mk r) (Prod.mk s))).symm x) y

end

end QuantumSwitch.Shannon
