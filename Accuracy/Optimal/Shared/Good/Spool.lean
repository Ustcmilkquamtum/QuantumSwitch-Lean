import Accuracy.Optimal.Precision.PrivatePotential
import Accuracy.Optimal.Shared.TapeCut

/-! # Propagating a matrix budget along coherent private input words -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {n : ℕ} {X E M N D : Type}

theorem snoc_power (A : CMatrix X) (x y : Path X n) (i j : X) :
    power (n+1) A (Path.snoc _ _ (i,x)) (Path.snoc _ _ (j,y)) =
      power n A x y * A i j := power_last A x y i j

theorem power_out (A : CMatrix X) (V : CMatrix N) :
    power (n+1) A ⊗ₖ V =
      Iso.perm (power n A ⊗ₖ (A ⊗ₖ V)) (Path.outgoing _ _ _) (Path.outgoing _ _ _) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  obtain ⟨⟨u,x⟩,rfl⟩ := (Path.snoc X n).surjective x
  obtain ⟨⟨v,y⟩,rfl⟩ := (Path.snoc X n).surjective y
  simp [Iso.perm,Path.outgoing,Path.incoming,Path.switch,snoc_power,mul_assoc]

theorem power_in (A : CMatrix E) (V : CMatrix D) :
    power (n+1) A ⊗ₖ V =
      Iso.perm (A ⊗ₖ (power n A ⊗ₖ V)) (Path.incoming _ _ _) (Path.incoming _ _ _) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  obtain ⟨⟨u,x⟩,rfl⟩ := (Path.snoc E n).surjective x
  obtain ⟨⟨v,y⟩,rfl⟩ := (Path.snoc E n).surjective y
  simp [Iso.perm,Path.incoming,snoc_power,mul_assoc,mul_left_comm]

theorem swap_tensor (A : CMatrix X) (B : CMatrix E) (V : CMatrix M) :
    Iso.perm (A ⊗ₖ (B ⊗ₖ V)) (Path.switch _ _ _) (Path.switch _ _ _) =
      B ⊗ₖ (A ⊗ₖ V) := by
  ext i j
  simp [Iso.perm,Path.switch,mul_left_comm]

variable [Fintype X] [Fintype E] [Fintype M] [Fintype N]
  [Fintype D] [DecidableEq X] [DecidableEq E]

theorem extend_le (A : Matrix (Path X n × M) (Path E n × D) ℂ)
    (B : Matrix (X × N) (E × M) ℂ)
    {U : CMatrix X} {V : CMatrix M} {W : CMatrix N} {J : CMatrix D}
    (hu : 0 ≤ U)
    (ha : Iso.back A (power n U ⊗ₖ V) ≤ (1 : CMatrix (Path E n)) ⊗ₖ J)
    (hb : Iso.back B (U ⊗ₖ W) ≤ (1 : CMatrix E) ⊗ₖ V) :
    Iso.back (Spool.extend A B) (power (n+1) U ⊗ₖ W) ≤
      (1 : CMatrix (Path E (n+1))) ⊗ₖ J := by
  rw [Spool.extend,Iso.back_comp,power_out,Iso.back_perm,Iso.back_kronecker,
    show Iso.back (1 : CMatrix (Path X n)) (power n U) = power n U by simp [Iso.back]]
  apply le_trans (Iso.back_mono _ (Iso.perm_mono _
    (Iso.left_mono (power_positive hu.posSemidef).nonneg hb)))
  rw [swap_tensor]
  have he : Iso.perm ((1 : CMatrix E) ⊗ₖ (power n U ⊗ₖ V)) (Equiv.refl _) (Equiv.refl _) =
      (1 : CMatrix E) ⊗ₖ (power n U ⊗ₖ V) := rfl
  rw [← he,Iso.back_perm,Iso.back_kronecker,Iso.back_one (by simp)]
  apply le_trans (Iso.perm_mono _ (Iso.left_mono (zero_le_one : 0 ≤ (1 : CMatrix E)) ha))
  simpa only [power_one] using (power_in (n:=n) (1 : CMatrix E) J).symm.le

end QuantumSwitch.Accuracy.Optimal.Shared.Good
