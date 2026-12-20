import Accuracy.TwoSidedCorrection.CommonState
import Accuracy.TwoSidedCorrection.ProjectedBound
import QuantumSwitch.Stinespring.JointTest

/-!
# Identification of the ideal logical isometry with the complete switch

Each pair of Kraus labels occurs coherently in both orders. The two
logical records are traced out only after the common amplitude estimate.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Wires Finset Ports Program Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {α β γ κ T A E : Type}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq κ]
  [Fintype T] [Fintype A] [Fintype E] [DecidableEq T] [DecidableEq A] [DecidableEq E]

theorem output_after_iso (F : ReferenceIsometry β (γ × κ)) (U : ReferenceIsometry α β) :
    (F.outputChannel.comp (Channel.ofReferenceIsometry U)).map =
      MatrixMap.ofKraus (slice (F.matrix * U.matrix)) := by
  apply LinearMap.ext
  intro X
  rw [Wires.comp_map, ReferenceIsometry.outputChannel_map, ← trace_slices, conjTranspose_mul]
  have hu : (Channel.ofReferenceIsometry U).map X = U.matrix * X * U.matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply U X
  rw [hu]
  simp only [Matrix.mul_assoc]

def logicalOrder (T A E : Type) : (Fin 2 × Logical T A E) ≃ ((Fin 2 × T) × A × E) where
  toFun p := ((p.1,p.2.1.1),p.2.1.2,p.2.2)
  invFun p := (p.1.1,(p.1.2,p.2.1),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def forget (T A E : Type) [Fintype T] [Fintype A] [Fintype E]
    [DecidableEq T] [DecidableEq A] [DecidableEq E] :=
  (ReferenceIsometry.ofEquiv (logicalOrder T A E)).outputChannel

omit [DecidableEq T] [Fintype E] [DecidableEq E] in
theorem zeroOrder_entry (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ)
    (i : A) (j : E) (x y : T) :
    zeroOrder U V ((x,i),j) y = (slice V j * slice U i) x y := by
  simp [zeroOrder, flipRecords, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul]

omit [DecidableEq T] [Fintype A] [DecidableEq A] in
theorem oneOrder_entry (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ)
    (i : A) (j : E) (x y : T) :
    oneOrder U V ((x,i),j) y = (slice U i * slice V j) x y := by
  simp [oneOrder, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

theorem switch_slices (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :
    slice ((ReferenceIsometry.ofEquiv (logicalOrder T A E)).matrix * ideal U V) =
      (fun p : A × E => switchOp (slice U p.1) (slice V p.2)) := by
  funext p
  ext ⟨c,x⟩ ⟨d,y⟩
  rw [slice_apply, rewire_mul_apply, switchOp_apply]
  change ideal U V (c,(x,p.1),p.2) (d,y) = _
  simp only [ideal, gate, Matrix.of_apply, zeroOrder_entry, oneOrder_entry]

def logicalIso (U : ReferenceIsometry T (T × A)) (V : ReferenceIsometry T (T × E)) :
    ReferenceIsometry (Fin 2 × T) (Fin 2 × Logical T A E) :=
  ⟨ideal U.matrix V.matrix, ideal_iso U.isometry V.isometry⟩

theorem exact_switch {Φ Ψ : Channel T T} (U : Dilation Φ A) (V : Dilation Ψ E) :
    (forget T A E).comp (Channel.ofReferenceIsometry (logicalIso U.iso V.iso)) = qSwitch Φ Ψ := by
  have hu : Φ.map = MatrixMap.ofKraus (slice U.iso.matrix) :=
    (congrArg Channel.map U.realizes.symm).trans (outputChannel_slices U.iso)
  have hv : Ψ.map = MatrixMap.ofKraus (slice V.iso.matrix) :=
    (congrArg Channel.map V.realizes.symm).trans (outputChannel_slices V.iso)
  apply channel_eq_of_map_eq
  rw [forget, output_after_iso, qSwitch_map_eq_ofKraus Φ Ψ hu hv]
  exact congrArg MatrixMap.ofKraus (switch_slices U.iso.matrix V.iso.matrix)

end

end QuantumSwitch.Accuracy.TwoSided.Routing
