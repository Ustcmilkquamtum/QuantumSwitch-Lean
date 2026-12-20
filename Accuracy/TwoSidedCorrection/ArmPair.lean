import Accuracy.TwoSidedCorrection.ArmControl

/-!
# Two arms sharing the same physical queries
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing.Arm

open Matrix QIT
open scoped Kronecker

noncomputable section

variable {X Y Q Z O M N M' N' : Type}
    [Fintype X] [Fintype Y] [Fintype Q] [Fintype Z] [Fintype O] [Fintype M] [Fintype N]
    [Fintype M'] [Fintype N']
    [DecidableEq X] [DecidableEq Y] [DecidableEq Q] [DecidableEq Z] [DecidableEq O]
    [DecidableEq M] [DecidableEq N] [DecidableEq M'] [DecidableEq N']

def pair (a : Arm X Y Q Z O M N) (b : Arm X Y Q Z O M' N') :
    Arm (Fin 2 × X) (Fin 2 × Y) Q Z O (M ⊕ M') (N ⊕ N') where
  before := ⟨start a.before.matrix b.before.matrix, start_iso a.before.isometry b.before.isometry⟩
  between := ⟨move a.between.matrix b.between.matrix,
    move_iso a.between.isometry b.between.isometry⟩
  after := ⟨finish a.after.matrix b.after.matrix, finish_iso a.after.isometry b.after.isometry⟩

theorem pair_fill (a : Arm X Y Q Z O M N) (b : Arm X Y Q Z O M' N')
    (K : Matrix Q Q ℂ) (D : Matrix O Z ℂ) :
    (pair a b).fill K D = gate (a.fill K D) (b.fill K D) := by
  simp only [fill, pair, Matrix.mul_assoc, query_move, move_start, finish_start]

end

end QuantumSwitch.Accuracy.TwoSided.Routing.Arm
