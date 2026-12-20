import Accuracy.TwoSidedCorrection.PairInput
import Accuracy.TwoSidedCorrection.PhysicalArm
import Accuracy.TwoSidedCorrection.ArmChannel

/-!
# Preparing the early Choi states with n ordinary B calls
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Program Wires
open scoped Kronecker

noncomputable section

set_option synthInstance.maxSize 4096

variable {T E : Type} {n : ℕ} [Fintype T] [Fintype E] [DecidableEq T] [DecidableEq E]

def earlyRestore (n : ℕ) (T : Type) :
    (Words n T × Words n T × Fin 2 × T) ≃ (Fin 2 × T × EarlyInput n T) where
  toFun p := (p.2.2.1,p.2.2.2,(),fun j => (p.2.1 j,p.1 j,()))
  invFun p := (fun j => (p.2.2.2 j).2.1,fun j => (p.2.2.2 j).1,p.1,p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev EarlyMemory (n : ℕ) (T : Type) := Words n T × Fin 2 × T

variable [Nonempty T]

def earlyChannel (n : ℕ) (B : Channel T T) : Channel (Fin 2 × T) (Fin 2 × T × EarlyInput n T) :=
  (Channel.ofReferenceIsometry (ReferenceIsometry.ofEquiv (earlyRestore n T))).comp
    (((Words.parallel B n).prod (Channel.idChannel (EarlyMemory n T))).comp
      (Channel.ofReferenceIsometry (pairs T (Fin 2 × T) n)))

omit [Fintype E] [DecidableEq E] in
theorem early_entry (V : Matrix (T × E) T ℂ) (e : Words n E) :
    (ReferenceIsometry.ofEquiv (earlyRestore n T)).matrix *
      (keep (EarlyMemory n T) (powerSlice V e) * (pairs T (Fin 2 × T) n).matrix) = earlyOp V e := by
  ext ⟨c,x,⟨⟩,u⟩ ⟨d,y⟩
  rw [rewire_mul_apply]
  change (keep (EarlyMemory n T) (powerSlice V e) * pairInput T (Fin 2 × T) n)
    ((fun j => (u j).2.1),(fun j => (u j).1),c,x) (d,y) = _
  rw [keep_mul_apply, pairInput_apply]
  simp [earlyOp, Auxiliary.spectator, Program.single, Matrix.one_apply, sample_power, ite_and]
  split_ifs <;> rfl

omit [Nonempty T] in
theorem parallel_slice {B : Channel T T} (V : Dilation B E) (n : ℕ) :
    (Words.parallel B n).map = MatrixMap.ofKraus (fun e : Words n E => powerSlice V.iso.matrix e) :=
  Words.parallel_kraus B ((congrArg Channel.map V.realizes.symm).trans (outputChannel_slices V.iso)) n

theorem early_kraus {B : Channel T T} (V : Dilation B E) (n : ℕ) :
    (earlyChannel n B).map = MatrixMap.ofKraus (fun e : Words n E => earlyOp V.iso.matrix e) := by
  have h := post_isometry (pre_isometry (iso_action (pairs T (Fin 2 × T) n))
    (prod_id_ofKraus (EarlyMemory n T) _ (parallel_slice V n)))
    (iso_action (ReferenceIsometry.ofEquiv (earlyRestore n T)))
  simpa only [earlyChannel, early_entry] using h

end

end QuantumSwitch.Accuracy.TwoSided.Routing
