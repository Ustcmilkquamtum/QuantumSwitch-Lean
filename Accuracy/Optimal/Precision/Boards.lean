import Accuracy.Optimal.Precision.Adjoin
import Accuracy.Optimal.Precision.GoodTail

/-! # Explicit coordinates for a tape and its reference -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

abbrev Outer := (C.env × WireOut k K) × (S.staged C a).tapes.End
abbrev Idle := Tape k q × S.Outer C a

def sheet (isA : Bool) :
    S.Evidence C a ≃ (Tape k q × Fin k) × S.Idle C a :=
  (S.staged C a).terminal.trans
    (if isA then
      ⟨fun p => ((p.1.1,p.1.2.2),p.1.2.1,p.2),
        fun u => ((u.1.1,u.2.1,u.1.2),u.2.2),fun _ => rfl,fun _ => rfl⟩
    else
      ⟨fun p => ((p.1.2.1,p.1.2.2),p.1.1,p.2),
        fun u => ((u.2.1,u.1.1,u.1.2),u.2.2),fun _ => rfl,fun _ => rfl⟩)

def board (isA : Bool) (M : CMatrix (Tape k q)) (W : CMatrix (Fin k)) :=
  adjoin (S.sheet C a isA) (M ⊗ₖ W)

variable (isA : Bool) (M N : CMatrix (Tape k q)) (V W : CMatrix (Fin k))

theorem boardA :
    S.board C a true M Z = attach C (S.campaign a) (leftTape C (S.campaign a) M) Z := by
  rw [(S.staged C a).left_shown]
  ext x y
  obtain ⟨⟨⟨p,u,i⟩,v⟩,rfl⟩ := (S.staged C a).terminal.symm.surjective x
  obtain ⟨⟨⟨p',u',j⟩,v'⟩,rfl⟩ := (S.staged C a).terminal.symm.surjective y
  simp only [board,adjoin.entry,sheet,Equiv.trans_apply,ite_true,
    showControl,Iso.perm,Matrix.of_apply,Equiv.apply_symm_apply,control_entry,
    Matrix.kroneckerMap_apply,Matrix.one_apply]
  split_ifs <;> simp_all

theorem boardB :
    S.board C a false M Z =
      attach C (S.campaign a) ((S.staged C a).rightTape (fun _ => M)) Z := by
  rw [(S.staged C a).right_shown]
  ext x y
  obtain ⟨⟨⟨p,u,i⟩,v⟩,rfl⟩ := (S.staged C a).terminal.symm.surjective x
  obtain ⟨⟨⟨p',u',j⟩,v'⟩,rfl⟩ := (S.staged C a).terminal.symm.surjective y
  simp only [board,adjoin.entry,sheet,Equiv.trans_apply,Bool.false_eq_true,ite_false,
    showControl,Iso.perm,Matrix.of_apply,Equiv.apply_symm_apply,control_entry,
    Matrix.kroneckerMap_apply,Matrix.one_apply]
  split_ifs <;> simp_all

theorem board_tape : S.takeTape C a isA M = S.board C a isA M 1 := by
  cases isA <;> simp [takeTape,boardA,boardB]

theorem board_adj :
    (S.board C a isA M Z)ᴴ = S.board C a isA Mᴴ Zᴴ := by
  rw [board,adjoin.adjoint,Matrix.conjTranspose_kronecker]
  rfl

theorem board_mul :
    S.board C a isA M Z * S.board C a isA N W = S.board C a isA (M*N) (Z*W) := by
  rw [board,board,adjoin.mul,← Matrix.mul_kronecker_mul]
  rfl

theorem board_id : S.board C a isA 1 1 = 1 := by
  rw [board,Matrix.one_kronecker_one,adjoin.one]

theorem board_zero : S.board C a isA 0 Z = 0 := by
  rw [board,Matrix.zero_kronecker,map_zero]

theorem board_zero_right : S.board C a isA M 0 = 0 := by
  rw [board,Matrix.kronecker_zero,map_zero]

theorem board_scale (z : ℂ) : S.board C a isA (z • M) Z = z • S.board C a isA M Z := by
  rw [board,Matrix.smul_kronecker,map_smul]
  rfl

theorem board_sum {I : Type} (D : Finset I) (f : I → CMatrix (Tape k q)) :
    (∑ i ∈ D, S.board C a isA (f i) Z) = S.board C a isA (∑ i ∈ D, f i) Z := by
  simp only [board,← map_sum]
  congr 1
  ext x y
  simp [Matrix.sum_apply,Finset.sum_mul]

def tile (isA : Bool) (s : Fin q) (M : CMatrix (Release k)) (Z : CMatrix (Fin k)) :=
  S.board C a isA (atSite s M) Z

def panel (isA : Bool) (b : Bit) (s : Fin q) (y z : Fin k) :=
  S.tile C a isA s (EX b y z) 1

def rPanel (isA : Bool) (s : Fin q) :=
  ∑ y, ∑ z, S.tile C a isA s (EX 1 y z) (columnUnit (y,z))

theorem panel_A (b : Bit) : S.Aline C a b s = S.panel C a true b s := by
  funext y z
  rw [panel,tile,boardA]
  rfl

theorem panel_B (b : Bit) : S.Bline C a b s = S.panel C a false b s := by
  funext y z
  rw [panel,tile,boardB]
  rfl

theorem rPanel_A : S.refA C a s = S.rPanel C a true s := by
  simp only [rPanel,tile,boardA,refA]

theorem rPanel_B : S.refB C a s = S.rPanel C a false s := by
  simp only [rPanel,tile,boardB,refB]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
