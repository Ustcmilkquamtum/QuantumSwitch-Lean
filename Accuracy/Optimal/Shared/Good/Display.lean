import Accuracy.Optimal.Precision.DuetTape
import Accuracy.Optimal.Shared.Good.Spool

/-! # Keeping a tilted word of earlier B releases as a spectator -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {K : ℕ} {X Y M D : Type}

def down (Y : Type) (e : X × M ≃ D) : Y × D ≃ X × Y × M where
  toFun z := ((e.symm z.2).1,z.1,(e.symm z.2).2)
  invFun z := (z.2.1,e (z.1,z.2.2))
  left_inv z := by simp
  right_inv z := by simp

def past (e : X × M ≃ D) (A : CMatrix X) (V : CMatrix M) :=
  Iso.perm (A ⊗ₖ V) e.symm e.symm

theorem past_extra (e : X × M ≃ D) (A : CMatrix X) (V : CMatrix M) (B : CMatrix Y) :
    B ⊗ₖ past e A V =
      Iso.perm (A ⊗ₖ (B ⊗ₖ V)) (down _ e) (down _ e) := by
  ext i j
  exact mul_left_comm _ _ _

def peelOut {n : ℕ} (e : Tape k (n+1) × M ≃ D) : D ≃ Tape k n × Release k × M :=
  e.symm.trans (Precision.Path.outgoing _ _ _)

theorem peelOut_past {n : ℕ} (e : Tape k (n+1) × M ≃ D) (B : CMatrix (Release k))
    (V : CMatrix M) :
    past e (power (n+1) B) V =
      Iso.perm (power n B ⊗ₖ (B ⊗ₖ V)) (peelOut e) (peelOut e) := by
  rw [past,power_out]
  rfl

variable {P : Recording k K q} {d : P.live 0} {T : DoubleTape k K q}
  (Z : T.Identifies P d) (s : Fin q)

include Z in
theorem display_A :
    P.A s = Iso.perm ((1 : CMatrix (Tape k s.val)) ⊗ₖ T.A s)
      (down _ (Z.mid s)) (down _ (Z.live s.castSucc)) := by
  ext ⟨r,x⟩ ⟨e,y⟩
  obtain ⟨⟨a,u⟩,rfl⟩ := (Z.mid s).surjective x
  obtain ⟨⟨b,v⟩,rfl⟩ := (Z.live s.castSucc).surjective y
  rw [Z.readA]
  simp [Iso.perm,down,Matrix.one_apply,ite_mul]

include Z in
theorem display_B :
    P.B s = Iso.perm ((1 : CMatrix (Tape k s.val)) ⊗ₖ T.B s)
      (peelOut (Z.live s.succ)) (down _ (Z.mid s)) := by
  ext x ⟨e,y⟩
  obtain ⟨⟨a,u⟩,rfl⟩ := (Z.live s.succ).surjective x
  obtain ⟨⟨b,v⟩,rfl⟩ := (Z.mid s).surjective y
  obtain ⟨⟨r,a⟩,rfl⟩ := (Precision.Path.snoc _ s.val).surjective a
  rw [Z.readB]
  simp [Iso.perm,peelOut,down,Precision.Path.outgoing,Precision.Path.incoming,
    Precision.Path.switch,Matrix.one_apply,ite_mul]

variable {A B : CMatrix (Release k)} (hb : 0 ≤ B)
  {U : CMatrix (T.live s.castSucc)} {V : CMatrix (T.mid s)} {W : CMatrix (T.live s.succ)}

include hb

theorem past_A (h : Iso.back (T.A s) (A ⊗ₖ V) ≤ (1 : CMatrix (Env k K)) ⊗ₖ U) :
    Iso.back (P.A s) (A ⊗ₖ past (Z.mid s) (power s.val B) V) ≤
      (1 : CMatrix (Env k K)) ⊗ₖ past (Z.live s.castSucc) (power s.val B) U := by
  rw [display_A Z,past_extra,past_extra,Iso.back_perm,Iso.back_kronecker,
    show Iso.back (1 : CMatrix (Tape k s.val)) (power s.val B) =
      power s.val B by simp [Iso.back]]
  exact Iso.perm_mono _ (Iso.left_mono (power_positive hb.posSemidef).nonneg h)

theorem past_B (h : Iso.back (T.B s) (B ⊗ₖ W) ≤ (1 : CMatrix (Env k K)) ⊗ₖ V) :
    Iso.back (P.B s) (past (Z.live s.succ) (power (s.val+1) B) W) ≤
      (1 : CMatrix (Env k K)) ⊗ₖ past (Z.mid s) (power s.val B) V := by
  rw [display_B Z,peelOut_past,past_extra,Iso.back_perm,Iso.back_kronecker,
    show Iso.back (1 : CMatrix (Tape k s.val)) (power s.val B) =
      power s.val B by simp [Iso.back]]
  exact Iso.perm_mono _ (Iso.left_mono (power_positive hb.posSemidef).nonneg h)

end QuantumSwitch.Accuracy.Optimal.Shared.Good
