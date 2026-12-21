import Accuracy.Optimal.Precision.Wave

/-!
# The inverse-link terms leave no derivative on a visible answer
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

open World Film Target MarkArray

namespace Wave

variable {X : Type} [Fintype X] [DecidableEq X]
  [NeZero k] (x y : Wave k K X) (a : Tag K) (c d : Bit)
  (G : Geometry k) (O : Angles k K) (M : MarkArray k X)

omit [Fintype X] [DecidableEq X] in
theorem corrected_reverse (p : Pair k) :
    x.corrected d c G O p.swap = x.pulse (A K) d c p.swap +
      ∑ t, ∑ r : Pair k, conj (energy G O c d p t r.1 r.2) • x.pulse (T t) d c r.swap := by
  unfold corrected
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => ?_)
  rw [energy_reverse]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

theorem transfer_corrected (h : c ≠ d) (p : Pair k) (D : CMatrix X) :
    x.field.duet (latent D (y.corrected c d G O p)) =
      (x.field-project a 1 c x.field).duet (latent D (y.corrected c d G O p)) +
      (latent Dᴴ (x.corrected d c G O p.swap)).duet (project a 1 c y.field) +
      (back a).paid c d p x.field y.field D := by
  have he (l : Label K) (r : Pair k) := transfer a 1 c d l r _ _ D h
    (x.law l c d r) (y.law l c d r)
  rw [corrected_reverse,corrected]
  simp only [map_add,map_sum,map_smul,duet_add_right,duet_add_left,
    duet_sum_left,duet_sum_right,duet_smul_left,duet_smul_right,starRingEnd_self_apply]
  simp only [he,crossing_A,crossing_T,add_zero,mul_add,Finset.sum_add_distrib]
  ring

omit [DecidableEq X] in
theorem ba_dual : x.ba d c G O (dual M) =
    ∑ p, latent (M p)ᴴ (x.corrected d c G O p.swap) := by
  unfold ba dual
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

theorem transfer_ba (h : c ≠ d) :
    x.field.duet (y.ba c d G O M) =
      (x.field-project a 1 c x.field).duet (y.ba c d G O M) +
      (x.ba d c G O (dual M)).duet (project a 1 c y.field) +
      reward x y c d M (back a) := by
  rw [ba_dual,duet_sum_left,ba,duet_sum_right,duet_sum_right,reward_eq,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ =>
    transfer_corrected x y a c d G O h p (M p)

end Wave

end QuantumSwitch.Accuracy.Optimal.Precision
