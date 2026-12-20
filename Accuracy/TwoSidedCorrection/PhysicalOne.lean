import Accuracy.TwoSidedCorrection.OneRead
import Accuracy.TwoSidedCorrection.PhysicalPrefix
import Accuracy.TwoSidedCorrection.FixedBound

/-!
# The retained-target arm with actual query holes

Neither its sender preparation nor its rotation depends on the channels.
Its receiver selection is a permutation of system wires only.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open QIT Auxiliary Program Ports Tracial
open scoped Kronecker

noncomputable section

abbrev Receivers (k : ℕ) (T : Type) := Words (k+1) T
abbrev Output (k n : ℕ) (T E : Type) := (T × Unused k T T) × FinalSpare n T E
abbrev MemoryA₁ (k n : ℕ) (T : Type) := T × EarlyInput n T × Receivers k T
abbrev MemoryB₁ (k n : ℕ) (T : Type) := Visible n T × Receivers k T × Receivers k T

variable {T E : Type} [Fintype T] [Fintype E] [DecidableEq T] [DecidableEq E]
  {k n L : ℕ}

def chooseReceiver (k : ℕ) (K : Matrix (Receivers k T) (Receivers k T) ℂ) :=
  (spectator (Label k T) K).submatrix (arrange k T T).symm id

variable [Nonempty T]

set_option synthInstance.maxSize 4096 in
def onePrep (s : Setup T k n L) : ReferenceIsometry (T × EarlyInput n T)
    (SenderFrame T (EarlyInput n T) (Receivers k T) (Receivers k T)) where
  matrix := preparation s.read.χ (block s.read.H) (earlyAverage n L T Unit Unit)
  isometry := s.read.moments.prepared_isometry (earlyAverage_norm s.positive s.count)
    s.read.rate s.small

set_option synthInstance.maxSize 4096 in
def oneRead (s : Setup T k n L) (E : Type) [Fintype E] [DecidableEq E] :
    ReferenceIsometry (SenderFrame T (FinalSpare n T E) (Receivers k T) (Receivers k T))
      (Output k n T E) where
  matrix := (liftRead (FinalSpare n T E) (Receivers k T) s.read.F *
    rotation (block s.read.H) (Receivers k T) (attach (Visible n T) (lateSelect n T E))).submatrix
      ((arrange k T T).symm.prodCongr (Equiv.refl (FinalSpare n T E))) id
  isometry := row_iso _ (iso_mul (liftRead_iso s.read.isometry)
    (rotation_iso s.read.moments (by rw [attach_adjoint, lateSelect_adjoint])))

set_option synthInstance.maxSize 4096 in
def oneArm (s : Setup T k n L) (E : Type) [Fintype E] [DecidableEq E] :
    Arm (T × EarlyInput n T) (Output k n T E) (Receivers k T) T (T × LateOutput n T E)
      (MemoryA₁ k n T) (MemoryB₁ k n T) :=
  oneFrame (onePrep s) (oneRead s E)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
theorem one_fill_sample (s : Setup T k n L) (K : Matrix (Receivers k T) (Receivers k T) ℂ)
    (V : Matrix (T × E) T ℂ) (e : Words n E) :
    (oneArm s E).fill K (liveRun n V) * single T (sample V e) =
      (chooseReceiver k K ⊗ₖ (1 : Matrix (FinalSpare n T E) (FinalSpare n T E) ℂ)) *
        (spectator (Label k T × Receivers k T) (spectator (LateOutput n T E) (selectWord T e)) *
          encodedOne n L s.read V) := by
  rw [oneArm, oneFrame_fill, Matrix.mul_assoc _ _ (single T (sample V e))]
  dsimp only [onePrep, oneRead]
  rw [read_through, encoded_sample s.read s.small s.positive s.count V e]
  simp only [Matrix.mul_assoc, livePhysical, chooseReceiver]

end

end QuantumSwitch.Accuracy.TwoSided.Routing
