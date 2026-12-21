import Accuracy.Optimal.Shared.BPrice.Gram

/-! # Input tests at each stage of an actual B call -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript PhysicalPlan

def inject (K : ℕ) (b e : Bit) : CMatrix (Fin k) →ₗ[ℂ] CMatrix (Code k K) where
  toFun M := Precision.boost b e e (fun _ => M)
  map_add' M N := by
    ext i j
    simp [Precision.boost]
    split <;> simp
  map_smul' z M := by
    ext i j
    simp [Precision.boost]

theorem inject_gram {L : Fin k → Fin k → CMatrix (Fin k)} (h : Gram L)
    (K : ℕ) (b e : Bit) : Gram (fun i j => inject K b e (L i j)) :=
  Gram.code K b e h

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

def stage : CMatrix (Fin k) →ₗ[ℂ] CMatrix (S.Evidence C a) where
  toFun T :=
    S.retainB C a F s * ((1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ
      ((((S.staged C a).deck.gate s).relay (resetLaw (inject K b e T))) ⊗ₖ
        Matrix.single n n (1:ℂ))) * (S.retainB C a F s)ᴴ
  map_add' T T' := by
    simp only [map_add,Matrix.add_kronecker,Matrix.kronecker_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' z T := by
    simp only [map_smul,Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.mul_smul,
      Matrix.smul_mul,RingHom.id_apply]

theorem stage_gram {L : Fin k → Fin k → CMatrix (Fin k)} (h : Gram L) :
    Gram (fun i j => stage S C a e s F n b (L i j)) := by
  let D := (S.staged C a).deck.gate s
  have hg := (((inject_gram h K b e).reset.right (Y:=D.S)).pull D.V).slot n
  have hv := (hg.left (Y:=Transcript k (s.val+1) s.val)).pull (S.retainB C a F s)ᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hv
  exact hv

def U (i j : Fin k) := stage S C a e s F n 0
    (S.activeY C a s n * columnUnit (i,j) * S.activeY C a s n)

def V (i j : Fin k) := stage S C a e s F n 1 (columnUnit (i,j))

theorem Q_proj : IsStarProjection (S.activeY C a s n) :=
  (((S.remembered C a) s).mid s n (byKey K)).alive.proj

theorem Q_large : (k:ℝ)/2 ≤ (S.activeY C a s n).trace.re := by
  let W := S.openedMid (Setting.select q a) s
  have h := S.trace (W.epoch.bank n.1) (W.allowed s.isLt s.isLt.le n.1)
  change _ ≤ ((S.saved (Setting.select q a) (atB s)).mid s n).By.trace.re
  erw [S.saved_B]
  exact h

theorem U_nonneg : nonneg (U S C a e s F n) := by
  have hh : (S.activeY C a s n)ᴴ = S.activeY C a s n := (Q_proj S C a s n).isSelfAdjoint
  have h := Gram.basic.pull (S.activeY C a s n)
  simp only [hh] at h
  exact (stage_gram S C a e s F n 0 h).positive

theorem V_nonneg : nonneg (V S C a e s F n) :=
  (stage_gram S C a e s F n 1 Gram.basic).positive

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
