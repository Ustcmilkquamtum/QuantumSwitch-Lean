import Accuracy.Optimal.Precision.StageRun

/-!
# A spectator visible at a given cut remains a spectator

The condition is enforced both for the operator and for its adjoint.
It includes control by the history available at the time of release.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

structure Carries (L : CMatrix J) (R : CMatrix I) (M : Matrix J I ℂ) : Prop where
  direct : L*M = M*R
  reverse : Lᴴ*M = M*Rᴴ

namespace Carries

variable {A : CMatrix X} {B : CMatrix J} {C : CMatrix I}
  {M : Matrix X J ℂ} {N : Matrix J I ℂ}

theorem comp (h : Carries A B M) (g : Carries B C N) : Carries A C (M*N) := by
  constructor
  · rw [← Matrix.mul_assoc,h.direct,Matrix.mul_assoc,g.direct,← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,h.reverse,Matrix.mul_assoc,g.reverse,← Matrix.mul_assoc]

theorem adjoint (h : Carries A B M) : Carries B A Mᴴ := by
  constructor
  · simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose h.reverse.symm
  · simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.direct.symm

theorem joined {P : Matrix I X ℂ} (h : Carries A B M) (g : Carries B C N)
    (p : Carries A C Pᴴ) : A * (M*N*P) = M*N*P * A := by
  simpa using ((h.comp g).comp p.adjoint).direct

theorem commute (h : Carries A B M) : A * (M*Mᴴ) = M*Mᴴ * A := (h.comp h.adjoint).direct

end Carries

namespace TwoStage

variable {q : ℕ} {P : TwoStage q X} {t : ℕ} {A : CMatrix X}

structure Spectator (P : TwoStage q X) (t : ℕ) (A : CMatrix X) where
  live : ∀ i : Fin (q+1), t ≤ 2*i.val → CMatrix (P.live i)
  mid : ∀ i : Fin q, t ≤ atB i → CMatrix (P.mid i)
  final : ∀ h : t ≤ 2*q, Carries A (live (Fin.last q) h) P.finish
  first : ∀ i (h : t ≤ atA i), Carries (mid i (Nat.le_succ_of_le h))
    (live i.castSucc h) (P.A i)
  second : ∀ i (h : t ≤ atB i), Carries
    (live i.succ (by rw [Fin.val_succ]; unfold atB at h; omega)) (mid i h) (P.B i)

namespace Spectator

variable (V : P.Spectator t A)

theorem through (i : Fin (q+1)) (h : t ≤ 2*i.val) :
    Carries A (V.live i h) (P.suffix i) := by
  induction i using Fin.reverseInduction with
  | last => rw [suffix_last]; exact V.final h
  | cast s ih =>
    have ht : t ≤ atB s := Nat.le_succ_of_le h
    rw [suffix_cast,between]
    exact ((ih (by rw [Fin.val_succ]; unfold atB at ht; omega)).comp
      (V.second s ht)).comp (V.first s h)

theorem middle (i : Fin q) (h : t ≤ atB i) :
    Carries A (V.mid i h) (P.between i) :=
  (V.through i.succ (by rw [Fin.val_succ]; unfold atB at h; omega)).comp (V.second i h)

include V in
theorem adapted (ht : t ≤ 2*q) : P.filtration.Local t A := by
  intro n hn
  change A * P.cut n = P.cut n * A
  rcases cases_time (q := q) n with h|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [cut_after _ h]
    exact (V.final ht).commute
  · rw [cut_A]
    exact (V.through i.castSucc hn).commute
  · rw [cut_mid]
    exact (V.middle i hn).commute

theorem before_A (i : Fin q) (h : t ≤ atA i) {M : Matrix (P.mid i) (P.live i.castSucc) ℂ}
    (g : Carries (V.mid i (Nat.le_succ_of_le h)) (V.live i.castSucc h) M) :
    A * (P.siteA i).insert M = (P.siteA i).insert M * A :=
  (((V.middle i (Nat.le_succ_of_le h)).comp g).comp (V.through i.castSucc h).adjoint).direct

theorem before_B (i : Fin q) (h : t ≤ atB i) {M : Matrix (P.live i.succ) (P.mid i) ℂ}
    (g : Carries (V.live i.succ (by rw [Fin.val_succ]; unfold atB at h; omega))
      (V.mid i h) M) :
    A * (P.siteB i).insert M = (P.siteB i).insert M * A :=
  (((V.through i.succ (by rw [Fin.val_succ]; unfold atB at h; omega)).comp g).comp
    (V.middle i h).adjoint).direct

end Spectator
end TwoStage

end QuantumSwitch.Accuracy.Optimal.Precision
