import Accuracy.Optimal.Precision.BankPlan

/-!
# Choosing the adaptive A and B filters at each history
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared
open scoped MatrixOrder ComplexOrder Kronecker

variable {q R : ℕ} {c B : ℝ}

structure Setting (k K q R : ℕ) [NeZero K] where
  G : Geometry k
  O : Angles k K
  c : ℝ
  B : ℝ
  calibration : CalibrationCode O c B
  radius : k ≤ R
  large : 1 ≤ B
  small : c ≤ 1/2
  budget : 4 * (q : ℝ) ≤ c*k*R

namespace Setting
variable [NeZero k] [NeZero K] (S : Setting k K q R)

include S
theorem positive : 0 < R := (NeZero.pos k).trans_le S.radius

theorem allowed {P : CMatrix (Fin k)}
    (h : IsStarProjection P) (hp : (1-P).rank * R ≤ 4*q) :
    FactorCut P S.c := by
  refine ⟨h.isSelfAdjoint,h.isIdempotentElem.eq,?_⟩
  have h' : ((1-P).rank : ℝ) * R ≤ 4 * (q : ℝ) := by exact_mod_cast hp
  exact le_of_mul_le_mul_right (h'.trans S.budget) (by exact_mod_cast S.positive)

variable (D : Bank k K) (h : D.charge R q q)
include h

theorem left (a : Fin K) : FactorCut (D.Px a) S.c :=
  S.allowed (D.allX _).projection (D.Px_lost h a)

theorem right (a : Fin K) : FactorCut (D.Py a) S.c :=
  S.allowed (D.bothA _ _).projection ((D.bothA_lost h _ _).trans (by omega))

theorem bottom : FactorCut D.By S.c :=
  S.allowed (D (byKey K)).alive.proj ((D.By_lost h).trans (by omega))

theorem trace : k/2 ≤ D.By.trace.re := by
  have hb := (S.bottom D h).loss
  rw [← proj_trace (D (byKey K)).alive.proj.one_sub, Matrix.trace_sub,
    Matrix.trace_one,Fintype.card_fin,Complex.sub_re,Complex.natCast_re] at hb
  have h' := mul_le_mul_of_nonneg_right S.small (Nat.cast_nonneg (α := ℝ) k)
  change (k : ℝ)/2 ≤ (D (byKey K)).alive.Q.trace.re
  linarith

theorem choose : ∃ C t, Calibrated S.O D.Px D.Py C t S.B :=
  S.calibration.2 D.Px D.Py (S.left D h) (S.right D h)

def plan (h : D.charge R q q) : Plan k K where
  O := S.O
  P := D.Px
  Q := D.Py
  C := Classical.choose (S.choose D h)
  t := Classical.choose (Classical.choose_spec (S.choose D h))

theorem ready : (S.plan D h).Good S.c S.B :=
  ⟨S.large,S.left D h,S.right D h,Classical.choose_spec
    (Classical.choose_spec (S.choose D h))⟩

theorem complete_A :
    ∑ r, (branch ((S.plan D h).successA S.G S.B) r)ᴴ *
      branch ((S.plan D h).successA S.G S.B) r = 1 :=
  (S.ready D h).iso _

theorem complete_B : ∑ r, (branch (successB D.By) r)ᴴ * branch (successB D.By) r = 1 :=
  iso_B (S.bottom D h)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
