import Accuracy.TwoSidedCorrection.OneFrame

/-!
# Sending the receiver before decoding the retained-target arm
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Auxiliary Program Ports Tracial
open scoped Kronecker

noncomputable section

variable {T α β σ r τ X Y : Type}

theorem row_mul [Fintype α] (e : Y → β) (A : Matrix β α ℂ) (B : Matrix α X ℂ) :
    A.submatrix e id * B = (A * B).submatrix e id := by
  ext i j
  rfl

theorem row_iso [Fintype β] [Fintype Y] [DecidableEq α] (e : Y ≃ β)
    {A : Matrix β α ℂ} (ha : Aᴴ * A = 1) : (A.submatrix e id)ᴴ * A.submatrix e id = 1 := by
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ha, Matrix.submatrix_id_id]

variable [Fintype T] [Fintype α] [Fintype β] [Fintype σ] [Fintype r] [Fintype τ]
  [DecidableEq T] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq r] [DecidableEq τ]

theorem read_through (e : Y ≃ (τ × r)) (K : Matrix r r ℂ)
    (H : Blocks T σ) (F : Matrix τ (T × σ) ℂ)
    (p : Matrix (T × β) (T × β) ℂ) (V : Matrix (T × β) (T × α) ℂ)
    (W : Matrix (SenderFrame T α σ r) X ℂ) :
    (liftRead β r F * rotation H r p).submatrix (e.prodCongr (Equiv.refl β)) id *
      withPorts σ r V * spectator (T × α × σ) K * W =
      ((spectator τ K).submatrix e id ⊗ₖ (1 : Matrix β β ℂ)) *
        (liftRead β r F * rotation H r p * withPorts σ r V * W) := by
  rw [row_mul, row_mul, row_mul, ← receiver_commute, Matrix.mul_assoc]
  exact (row_mul (e.prodCongr (Equiv.refl β)) (spectator τ K ⊗ₖ (1 : Matrix β β ℂ)) _).symm

end

end QuantumSwitch.Accuracy.TwoSided.Routing
