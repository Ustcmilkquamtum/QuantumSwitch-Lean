import Accuracy.TwoSidedCorrection.PhysicalOne
import QuantumSwitch.Channels.Parallel

/-!
# Aligning private and system records

For a fixed word of private receiver indices, the physical readout
selects system wires only. Its matrix is obtained by selecting rows of
the fully purified readout with the corresponding record ordering.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open QIT Auxiliary Program Ports Wires
open scoped Kronecker

noncomputable section

variable {k n : ℕ} {T A E : Type}

def powerSlice (U : Matrix (T × A) T ℂ) (a : Words n A) :=
  Words.tensor (fun j => slice U (a j))

def wordPair (x : Words n T) (a : Words n A) : Words n (T × A) := fun j => (x j,a j)

theorem powerSlice_apply (U : Matrix (T × A) T ℂ) (a : Words n A) (x y : Words n T) :
    powerSlice U a x y = power n U (wordPair x a) y := rfl

theorem wordPair_extract (s : Fin (k+1)) (x : T) (u : Words k T) (a : Words (k+1) A) :
    wordPair ((extract T s).symm (x,u)) a =
      (extract (T × A) s).symm ((x,a s),wordPair u (a ∘ s.succAbove)) := by
  apply (extract (T × A) s).injective
  rw [Equiv.apply_symm_apply, extract_apply]
  have h := (extract T s).apply_symm_apply (x,u)
  rw [extract_apply] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (Prod.ext h₁ rfl) (funext fun j => Prod.ext (congrFun h₂ j) rfl)

def chosenRow (a : Words (k+1) A) (p : T × Unused k T T) :
    (T × A) × Unused k T (T × A) :=
  ((p.1,a p.2.1.1),p.2.1,wordPair p.2.2 (a ∘ p.2.1.1.succAbove))

def privateRow (e : Words n E) (u : FinalSpare n T E) : LiveSpare n T E :=
  (u.1,joinWords _ T E (u.2,e))

def jointRow (a : Words (k+1) A) (e : Words n E) (u : Output k n T E) : Joint k n T A E :=
  (chosenRow a u.1,privateRow e u.2)

variable [DecidableEq T] [DecidableEq E]

theorem choose_powerSlice (U : Matrix (T × A) T ℂ) (a : Words (k+1) A) :
    chooseReceiver k (powerSlice U a) = (selected k U).submatrix (chosenRow a) id := by
  ext ⟨x,⟨s,b⟩,u⟩ ⟨l,y⟩
  change (1 : Matrix (Label k T) (Label k T) ℂ) (s,b) l *
    powerSlice U a ((extract T s).symm (x,u)) y =
    (1 : Matrix (Label k T) (Label k T) ℂ) (s,b) l *
      power (k+1) U ((extract (T × A) s).symm ((x,a s),wordPair u (a ∘ s.succAbove))) y
  rw [powerSlice_apply, wordPair_extract]

theorem selectWord_private (e : Words n E) :
    spectator (LateOutput n T E) (selectWord T e) =
      (1 : Matrix (LiveSpare n T E) (LiveSpare n T E) ℂ).submatrix (privateRow e) id := by
  ext ⟨a,u⟩ ⟨b,v⟩
  simp [privateRow, spectator, selectWord_apply, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

variable [Fintype T] [Fintype E]

set_option synthInstance.maxSize 4096 in
theorem joint_powerSlice (U : Matrix (T × A) T ℂ) (a : Words (k+1) A) (e : Words n E) :
    (chooseReceiver k (powerSlice U a) ⊗ₖ (1 : Matrix (FinalSpare n T E) (FinalSpare n T E) ℂ)) *
      spectator (Label k T × Receivers k T) (spectator (LateOutput n T E) (selectWord T e)) =
    (selected k U ⊗ₖ (1 : Matrix (LiveSpare n T E) (LiveSpare n T E) ℂ)).submatrix
      (jointRow a e) id := by
  rw [spectator, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    choose_powerSlice, selectWord_private]
  rfl

set_option synthInstance.maxSize 4096 in
theorem one_private [Nonempty T] {L : ℕ} (s : Setup T k n L) (U : Matrix (T × A) T ℂ)
    (V : Matrix (T × E) T ℂ) (a : Words (k+1) A) (e : Words n E) :
    (oneArm s E).fill (powerSlice U a) (liveRun n V) * single T (sample V e) =
      (oneBranch n L s.read U V).submatrix (jointRow a e) id := by
  rw [one_fill_sample, ← Matrix.mul_assoc, joint_powerSlice, row_mul]
  rfl

end

end QuantumSwitch.Accuracy.TwoSided.Routing
