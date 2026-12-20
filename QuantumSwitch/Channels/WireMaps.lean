import QuantumSwitch.Channels.Compose

/-!
# Elementary channel equalities used in preparing and consuming a program
-/

namespace QuantumSwitch.Wires

open QIT Matrix

noncomputable section

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem reindex_map (e : A ≃ B) (X : CMatrix A) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  change MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv e) X = _
  rw [MatrixMap.ofReferenceIsometry_apply]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
  · rw [rewire_mul_apply]
    simp [Matrix.conjTranspose_apply, ReferenceIsometry.ofEquiv_matrix_apply]
  · intro a _ ha
    have h : j ≠ e a := fun hj => ha (by rw [hj, e.symm_apply_apply])
    simp [Matrix.conjTranspose_apply, ReferenceIsometry.ofEquiv_matrix_apply, h]
  · simp

theorem prod_map (F : Channel A B) (G : Channel C D) (X : CMatrix A) (Y : CMatrix C) :
    (F.prod G).map (Matrix.kronecker X Y) = Matrix.kronecker (F.map X) (G.map Y) :=
  MatrixMap.kron_apply_kronecker _ _ _ _

theorem prod_id_map (F : Channel A B) (X : CMatrix A) (Y : CMatrix C) :
    (F.prod (Channel.idChannel C)).map (Matrix.kronecker X Y) =
      Matrix.kronecker (F.map X) Y := by
  rw [prod_map, idChannel_map]
  rfl

theorem comp_map (F : Channel B C) (G : Channel A B) (X : CMatrix A) :
    (F.comp G).map X = F.map (G.map X) := rfl

/-- Slice through a spectator register without introducing raw lambda matrices. -/
def block (X : CMatrix (A × C)) (i j : C) : CMatrix A :=
  X.submatrix (fun a => (a,i)) (fun b => (b,j))

theorem prod_id_entry (F : Channel A B) (X : CMatrix (A × C)) (b b' : B) (i j : C) :
    (F.prod (Channel.idChannel C)).map X (b,i) (b',j) = F.map (block X i j) b b' :=
  MatrixMap.kron_idChannel_apply_slice _ _ _ _

/-- A single supplied copy of a physical state. -/
def stock (σ : State A) : Channel Unit A := Channel.prepare fun _ => σ

@[simp] theorem stock_unit (σ : State A) : (stock σ).map 1 = σ.matrix := by
  simp [stock, Channel.prepare_map]

end

end QuantumSwitch.Wires
