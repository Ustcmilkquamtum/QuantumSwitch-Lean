import Accuracy.Optimal.Precision.TargetStrip

/-!
# The two differential forms and their fixed output observable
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

open World Film Target

abbrev MarkArray (k : ℕ) (X : Type) := Pair k → CMatrix X

variable {X : Type} [Fintype X] [DecidableEq X]

namespace MarkArray

def dual (M : MarkArray k X) : MarkArray k X := fun p => (M p.swap)ᴴ

omit [Fintype X] [DecidableEq X] in
@[simp] theorem dual_dual (M : MarkArray k X) : dual (dual M) = M := by
  funext p
  simp [dual]

def endpoint (M : MarkArray k X) : CMatrix (Fin k × X) :=
  ∑ p, columnUnit p ⊗ₖ M p

omit [Fintype X] [DecidableEq X] in
theorem dual_endpoint (M : MarkArray k X) : endpoint (dual M) = (endpoint M)ᴴ := by
  simp only [endpoint,dual,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,
    Lens.col_adjoint]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

end MarkArray

structure Wave (k K : ℕ) (X : Type) [NeZero k] where
  field : Output k K X
  pulse : Label K → Bit → Bit → Pair k → Output k K X
  law : ∀ l c d p, Moves l c d p field (pulse l c d p) (pulse l d c p.swap)

namespace Wave

open MarkArray

variable [NeZero k] (x y : Wave k K X) (a : Tag K) (b c d : Bit)
  (G : Geometry k) (O : Angles k K) (P M : MarkArray k X)

def lift (l : Label K) := ∑ p, latent (M p) (x.pulse l c d p)

def ab := x.lift c d P (U K) - x.lift c d M (B K)

def corrected (p : Pair k) := x.pulse (A K) c d p +
  ∑ t, ∑ r : Pair k, energy G O c d p t r.1 r.2 • x.pulse (T t) c d r

def ba := ∑ p, latent (M p) (x.corrected c d G O p)

def reward (D : Lens K) :=
  (D.strip c x.field).duet (Film.act (MarkArray.endpoint M) (D.strip d y.field))

theorem reward_eq (D : Lens K) : reward x y c d M D =
    ∑ p, D.paid c d p x.field y.field (M p) := by
  rw [reward,MarkArray.endpoint,Film.act_sum,duet_sum_right]
  rfl

omit [DecidableEq X] in
theorem lift_dual (l : Label K) : x.lift d c (dual M) l =
    ∑ p, latent (M p)ᴴ (x.pulse l d c p.swap) := by
  unfold lift dual
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

theorem transfer_lift (h : c ≠ d) (l : Label K) :
    x.field.duet (y.lift c d M l) =
      (x.field-project a b c x.field).duet (y.lift c d M l) +
      (x.lift d c (dual M) l).duet (project a b c y.field) +
      ∑ p, crossing a b c d l p x.field y.field (M p) := by
  rw [lift_dual,duet_sum_left,lift,duet_sum_right,duet_sum_right,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => transfer a b c d l p _ _ (M p) h
    (x.law l c d p) (y.law l c d p)

theorem transfer_ab (h : c ≠ d) :
    x.field.duet (y.ab c d P M) =
      (x.field-project a 0 c x.field).duet (y.ab c d P M) +
      (x.ab d c (dual P) (dual M)).duet (project a 0 c y.field) +
      (reward x y c d P (top a) - reward x y c d M (side a)) := by
  rw [ab,ab,duet_sub_left (x.lift d c (dual P) (U K)),duet_sub_right,duet_sub_right,
    transfer_lift x y a 0 c d P h,transfer_lift x y a 0 c d M h,
    reward_eq,reward_eq]
  simp only [crossing_U,crossing_B]
  ring

end Wave

end QuantumSwitch.Accuracy.Optimal.Precision
