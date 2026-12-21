import Accuracy.Optimal.Precision.Boards

/-! # Moving a free coordinate into the place of the reference -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared
section

variable {X Y D : Type} [DecidableEq D]
    (E : Y ≃ (X × Fin k) × D)

def swapSlot :
    Fin k × Y ≃ (X × Fin k) × (Fin k × D) :=
  (Equiv.prodCongr (Equiv.refl _) E).trans
    ⟨fun p => ((p.2.1.1,p.1),p.2.1.2,p.2.2),fun u => (u.1.2,(u.1.1,u.2.1),u.2.2),
      fun _ => rfl,fun _ => rfl⟩

theorem swap_adjoin (M : CMatrix X) (Z : CMatrix (Fin k)) :
    adjoin (swapSlot E) (M ⊗ₖ Z) =
      Z ⊗ₖ adjoin E (M ⊗ₖ (1 : CMatrix (Fin k))) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  change (M (E x).1.1 (E y).1.1 * Z i j) *
    (1 : CMatrix (Fin k × D)) ((E x).1.2,(E x).2) ((E y).1.2,(E y).2) =
      Z i j * (M (E x).1.1 (E y).1.1 * (1 : CMatrix (Fin k)) (E x).1.2 (E y).1.2 *
        (1 : CMatrix D) (E x).2 (E y).2)
  simp [Matrix.one_apply,ite_and,ite_mul,mul_ite,mul_comm]

end

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (onA : Bool)

def publicSlot :
    Fin k × S.Evidence C a ≃ (Tape k q × Fin k) × (Fin k × S.Idle C a) :=
  swapSlot (S.sheet C a onA)

theorem public_adjoin (M : CMatrix (Tape k q)) :
    adjoin (S.publicSlot C a onA) (M ⊗ₖ Z) =
      Z ⊗ₖ S.board C a onA M 1 :=
  swap_adjoin _ _ _

theorem public_ref (M : CMatrix (Tape k q)) :
    adjoin (S.sheet C a onA) (M ⊗ₖ (1 : CMatrix (Fin k))) = S.takeTape C a onA M := by
  rw [board_tape]
  rfl

theorem public_tape (M : CMatrix (Tape k q)) :
    adjoin (S.publicSlot C a onA) (M ⊗ₖ (1 : CMatrix (Fin k))) =
      (1 : CMatrix (Fin k)) ⊗ₖ S.takeTape C a onA M := by
  rw [public_adjoin,board_tape]

theorem public_joint (b : Bit) (D : Finset (Fin q)) :
    adjoin (S.publicSlot C a onA) (jointBell b D) =
      ∑ s ∈ D, ∑ y, ∑ z, columnUnit (y,z) ⊗ₖ S.panel C a onA b s y z := by
  simp only [jointBell,map_sum,public_adjoin,panel,tile]

theorem internal_joint (D : Finset (Fin q)) :
    adjoin (S.sheet C a onA) (jointBell 1 D) = ∑ s ∈ D, S.rPanel C a onA s := by
  simp only [jointBell,map_sum,rPanel,tile,board]

theorem take_star (M : CMatrix (Tape k q)) :
    (S.takeTape C a onA M)ᴴ = S.takeTape C a onA Mᴴ := by
  rw [board_tape,board_tape,board_adj,Matrix.conjTranspose_one]

theorem take_mul (M N : CMatrix (Tape k q)) :
    S.takeTape C a onA M * S.takeTape C a onA N = S.takeTape C a onA (M*N) := by
  rw [board_tape,board_tape,board_tape,board_mul,Matrix.one_mul]

theorem take_proj {P : CMatrix (Tape k q)} (h : IsStarProjection P) :
    IsStarProjection (S.takeTape C a onA P) := by
  refine ⟨?_,?_⟩
  · change _ * _ = _
    rw [take_mul,h.isIdempotentElem.eq]
  · change (S.takeTape C a onA P)ᴴ = _
    rw [take_star,show Pᴴ = P from h.isSelfAdjoint]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
