import Accuracy.TwoSidedCorrection.PhysicalLive

/-!
# Receiver Kraus matrices commute with all sender operations

This algebra is valid for arbitrary receiver matrices. It never grants
the circuit access to the label of a Kraus matrix.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial Ports Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T α β σ r τ : Type} [Fintype T] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [Fintype τ] [DecidableEq T] [DecidableEq α] [DecidableEq β] [DecidableEq σ]
  [DecidableEq r] [DecidableEq τ]

theorem receiver_live (K : Matrix r r ℂ) (V : Matrix (T × β) (T × α) ℂ) :
    spectator (T × β × σ) K * withPorts σ r V =
      withPorts σ r V * spectator (T × α × σ) K := by
  simp only [spectator, withPorts, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem receiver_rotation (K : Matrix r r ℂ) (H : Blocks T σ) (p : Matrix (T × α) (T × α) ℂ) :
    spectator (T × α × σ) K * rotation H r p =
      rotation H r p * spectator (T × α × σ) K := by
  apply exp_intertwines
  apply generators_intertwine _ (receiver_live K p)
  simp only [spectator, correction, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem receiver_liftRead (K : Matrix r r ℂ) (F : Matrix τ (T × σ) ℂ) :
    (spectator τ K ⊗ₖ (1 : Matrix α α ℂ)) * liftRead α r F =
      liftRead α r F * spectator (T × α × σ) K := by
  ext ⟨⟨a,i⟩,u⟩ ⟨⟨x,v,s⟩,j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, liftRead_entry, spectator,
    Matrix.one_apply, ite_mul, mul_ite, sum_ite_irrel, mul_comm]

theorem receiver_commute (K : Matrix r r ℂ) (H : Blocks T σ) (F : Matrix τ (T × σ) ℂ)
    (p : Matrix (T × β) (T × β) ℂ) (V : Matrix (T × β) (T × α) ℂ) :
    (spectator τ K ⊗ₖ (1 : Matrix β β ℂ)) *
      (liftRead β r F * rotation H r p * withPorts σ r V) =
      liftRead β r F * rotation H r p * withPorts σ r V * spectator (T × α × σ) K := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, receiver_liftRead, Matrix.mul_assoc _ _ (rotation H r p),
    receiver_rotation, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (withPorts σ r V),
    receiver_live, ← Matrix.mul_assoc]

end

end QuantumSwitch.Accuracy.TwoSided.Program
