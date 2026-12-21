import Accuracy.Optimal.Moderate.Bank

/-! # The causal instrument for the two successful stages -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

inductive Job
  | first
  | second
  | idle
  deriving DecidableEq

def taskAt (f : Flag) : Job :=
  if f = (true,.inl 0) then .first else if f = (true,.inl 1) then .second else .idle

@[simp] theorem task_first : taskAt (true,.inl 0) = .first := by simp [taskAt]

@[simp] theorem task_second : taskAt (true,.inl 1) = .second := by simp [taskAt]

structure Thresholds (k : ℕ) where
  first : ℕ
  second : ℕ
  hfirst : k ≤ first
  hsecond : k ≤ second

namespace Thresholds

variable {k : ℕ} [NeZero k] (R : Thresholds k)

abbrev Config (k : ℕ) := Bank k × Bank k
abbrev Memory (z : Config k) := z.1.Mem × z.2.Mem

def support (z : Config k) : CMatrix (Memory z) :=
  z.1.guard R.first ⊗ₖ z.2.guard R.second

omit [NeZero k] in
theorem support_proj (z : Config k) : IsStarProjection (R.support z) :=
  kron_proj (z.1.guard_proj _) (z.2.guard_proj _)

abbrev Outcome (z : Config k) : Job → Type
  | .first => z.1.Event R.first
  | .second => z.2.Event R.second
  | .idle => Unit

instance (z : Config k) (j : Job) : Fintype (R.Outcome z j) := by
  cases j <;> simp only [Outcome] <;> infer_instance

abbrev after (z : Config k) : ∀ j, R.Outcome z j → Config k
  | .first, r => (z.1.after r,z.2)
  | .second, r => (z.1,z.2.after r)
  | .idle, _ => z

def op (z : Config k) : ∀ j (r : R.Outcome z j),
    Matrix (Fin k × Memory (R.after z j r)) (Fin k × Memory z) ℂ
  | .first, r => leftPart (z.1.op r) (z.2.guard R.second)
  | .second, r => rightPart (z.2.op r) (z.1.guard R.first)
  | .idle, _ => (1 : CMatrix (Fin k)) ⊗ₖ R.support z

theorem complete (z : Config k) (j : Job) :
    ∑ r : R.Outcome z j, (R.op z j r)ᴴ * R.op z j r =
      (1 : CMatrix (Fin k)) ⊗ₖ R.support z := by
  cases j with
  | first =>
    change (∑ r : z.1.Event R.first,
      (leftPart (z.1.op r) (z.2.guard R.second))ᴴ * leftPart (z.1.op r) (z.2.guard R.second)) = _
    have h := z.2.guard_proj R.second
    simp only [leftPart_adjoint,leftPart_mul,show (z.2.guard R.second)ᴴ = _ from h.isSelfAdjoint,
      h.isIdempotentElem.eq,leftPart_sum,z.1.complete R.hfirst,leftPart_kron,support]
  | second =>
    change (∑ r : z.2.Event R.second,
      (rightPart (z.2.op r) (z.1.guard R.first))ᴴ * rightPart (z.2.op r) (z.1.guard R.first)) = _
    have h := z.1.guard_proj R.first
    simp only [rightPart_adjoint,rightPart_mul,show (z.1.guard R.first)ᴴ = _ from h.isSelfAdjoint,
      h.isIdempotentElem.eq,rightPart_sum,z.2.complete R.hsecond,rightPart_kron,support]
  | idle =>
    let P := (1 : CMatrix (Fin k)) ⊗ₖ R.support z
    change (∑ _ : Unit, Pᴴ * P) = P
    have h : IsStarProjection P := kron_proj (IsStarProjection.one _) (R.support_proj z)
    simp [show Pᴴ = P from h.isSelfAdjoint,h.isIdempotentElem.eq]

theorem compatible (z : Config k) (j : Job) (r : R.Outcome z j) :
    ((1 : CMatrix (Fin k)) ⊗ₖ R.support (R.after z j r)) * R.op z j r =
      R.op z j r := by
  cases j with
  | first =>
    dsimp only [support,after,op]
    rw [← leftPart_kron,leftPart_mul,z.1.compatible R.hfirst,
      (z.2.guard_proj R.second).isIdempotentElem.eq]
  | second =>
    dsimp only [support,after,op]
    rw [← rightPart_kron,rightPart_mul,z.2.compatible R.hsecond,
      (z.1.guard_proj R.first).isIdempotentElem.eq]
  | idle =>
    exact (kron_proj (IsStarProjection.one (CMatrix (Fin k)))
      (R.support_proj z)).isIdempotentElem.eq

def instrument (n : ℕ) : Machine k n where
  Config := Config k
  Memory := Memory
  start := (Bank.initial k,Bank.initial k)
  initial := (0,0)
  support := R.support
  support_start := by rw [support,Bank.guard_initial,Bank.guard_initial,one_kronecker_one]
  Outcome z _ f := R.Outcome z (taskAt f)
  next z _ f := R.after z (taskAt f)
  op z _ f := R.op z (taskAt f)
  bounded z := projection_bound (kron_proj (IsStarProjection.one _) (R.support_proj z))
  complete z _ f := R.complete z (taskAt f)
  compatible z _ f := R.compatible z (taskAt f)

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
