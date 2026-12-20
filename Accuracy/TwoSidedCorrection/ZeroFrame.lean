import Accuracy.TwoSidedCorrection.OneRead
import Accuracy.TwoSidedCorrection.RecordProjection

/-!
# Wire frames for the encoded-target arm

The early ancillary input is retained, including in superpositions of
the two arms. The selected system is the live input of the last block.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open QIT Auxiliary Program Ports
open scoped Kronecker

noncomputable section

variable {T α β τ r W : Type}

def stripEarly (T α : Type) : (T × Unit × α) ≃ (T × α) where
  toFun p := (p.1,p.2.2)
  invFun p := (p.1,(),p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def zeroInput (r τ α : Type) : (r × τ × α) ≃ ((τ × r) × α) where
  toFun p := ((p.2.1,p.1),p.2.2)
  invFun p := (p.1.2,p.1.1,p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def zeroLiveIn (α : Type) (e : (τ × r) ≃ (T × W)) : (T × W × α) ≃ ((τ × r) × α) :=
  (Equiv.prodAssoc T W α).symm.trans (e.symm.prodCongr (Equiv.refl α))

def zeroLiveOut (T W β α : Type) : ((T × β) × W × α) ≃ ((T × W) × β × α) where
  toFun p := ((p.1.1,p.2.1),p.1.2,p.2.2)
  invFun p := ((p.1.1,p.2.1),p.1.2,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def zeroReturn (T W β α : Type) : ((T × W) × β × α) ≃ (((T × β) × W) × α) where
  toFun p := (((p.1.1,p.2.1),p.1.2),p.2.2)
  invFun p := ((p.1.1.1,p.1.2),p.1.1.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem zero_receiver [DecidableEq τ] [DecidableEq α] (K : Matrix r r ℂ) :
    (K ⊗ₖ (1 : Matrix (τ × α) (τ × α) ℂ)).submatrix (zeroInput r τ α).symm (zeroInput r τ α).symm =
      spectator τ K ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨⟨s,x⟩,u⟩ ⟨⟨t,y⟩,v⟩
  change K x y * (1 : Matrix (τ × α) (τ × α) ℂ) (s,u) (t,v) = _
  simp [spectator, Matrix.one_apply, mul_ite, ite_and, ite_mul]
  split_ifs <;> grind

theorem zero_query [DecidableEq W] [DecidableEq α] (D : Matrix (T × β) T ℂ)
    (e : (τ × r) ≃ (T × W)) :
    (D ⊗ₖ (1 : Matrix (W × α) (W × α) ℂ)).submatrix
      (zeroLiveOut T W β α).symm (zeroLiveIn α e).symm =
      (((D ⊗ₖ (1 : Matrix W W ℂ)).submatrix id e) ⊗ₖ (1 : Matrix α α ℂ)).submatrix
        (zeroReturn T W β α) id := by
  ext ⟨⟨x,w⟩,b,u⟩ ⟨a,v⟩
  change D (x,b) (e a).1 * (1 : Matrix (W × α) (W × α) ℂ) (w,u) ((e a).2,v) =
    D (x,b) (e a).1 * (1 : Matrix W W ℂ) w (e a).2 * (1 : Matrix α α ℂ) u v
  simp [Matrix.one_apply, mul_ite, ite_and]
  split_ifs <;> grind

variable [Fintype T] [Fintype α] [Fintype β] [Fintype τ] [Fintype r] [Fintype W]
  [DecidableEq T] [DecidableEq α] [DecidableEq β] [DecidableEq τ] [DecidableEq r] [DecidableEq W]

def zeroPrep (α : Type) [Fintype α] [DecidableEq α] (Z : ReferenceIsometry T (τ × r)) :
    ReferenceIsometry (T × Unit × α) ((τ × r) × α) where
  matrix := (Z.matrix ⊗ₖ (1 : Matrix α α ℂ)).submatrix id (stripEarly T α)
  isometry := by
    rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Z.isometry,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

def zeroFrame (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Z : ReferenceIsometry T (τ × r)) (e : (τ × r) ≃ (T × W)) :
    Arm (T × Unit × α) ((T × W) × β × α) r T (T × β) (τ × α) (W × α) :=
  Arm.framed (zeroPrep α Z) ⟨1,by simp⟩ (zeroInput r τ α) (zeroLiveIn α e) (zeroLiveOut T W β α)

theorem zeroPrep_sample (Z : ReferenceIsometry T (τ × r)) (v : Unit × α → ℂ) :
    (zeroPrep α Z).matrix * single T v = single (τ × r) (fun x => v ((),x)) * Z.matrix := by
  ext ⟨a,u⟩ y
  simp [zeroPrep, stripEarly, single, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_irrel, mul_comm]

theorem zeroFrame_fill (Z : ReferenceIsometry T (τ × r)) (e : (τ × r) ≃ (T × W))
    (K : Matrix r r ℂ) (D : Matrix (T × β) T ℂ) (v : Unit × α → ℂ)
    (x y : T) (a : W) (b : β) (u : α) :
    ((zeroFrame α β Z e).fill K D * single T v) ((x,a),b,u) y =
      ((D ⊗ₖ (1 : Matrix W W ℂ)) * ((spectator τ K).submatrix e.symm id * Z.matrix))
        ((x,b),a) y * v ((),u) := by
  rw [zeroFrame, Arm.fill_framed]
  dsimp only
  rw [Matrix.one_mul, zero_receiver, zero_query, row_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_assoc _ _ (single T v), zeroPrep_sample, row_mul,
    ← Matrix.mul_assoc, single_transfer, Matrix.mul_assoc]
  have he : ((D ⊗ₖ (1 : Matrix W W ℂ)).submatrix id e) * spectator τ K =
      (D ⊗ₖ (1 : Matrix W W ℂ)) * (spectator τ K).submatrix e.symm id := by
    symm
    rw [← Matrix.submatrix_id_id (_ * _), ← Matrix.submatrix_mul_equiv _ _ _ e]
    simp
  rw [he, Matrix.mul_assoc]
  simp [zeroReturn, single, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, mul_comm]

end

end QuantumSwitch.Accuracy.TwoSided.Routing
