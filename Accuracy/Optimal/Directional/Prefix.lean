import Accuracy.Optimal.Directional.Bell
import Accuracy.Optimal.Precision.Signed.Density
import Accuracy.Optimal.Moments.Unitary

/-!
# Every cut of the recording procedure satisfies both exponential tests

The bound is charged to the full load. It remains uniform at a short
prefix, including the empty prefix. A second test applies to the
reduced density after moving the target group to a spectator.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open Double

def Moment (ρ : CMatrix (Tape k n)) (A t : ℝ) : Prop :=
  ∀ u v : Axes k, ∀ c d : Bit, c ≠ d →
    Signed.price ρ ((u.rep n).act (Signed.probe v c d t)⁻¹) ≤ Real.exp (A*k)

structure Paid (P : Chain k q) (U : Basis k) (A t : ℝ) : Prop where
  bound : ∃ b z : ℝ, 0 ≤ z ∧ b + q * z ≤ A*k ∧
    ∀ u v : Axes k, Nonempty (Account P U u v (gain t) b z)
  normalized : weight P.start ≤ 1
  split : Nonempty P.Split

variable {P : Chain k q} {U : Basis k} {A t : ℝ}

theorem prefix_density {X : Register} (f : Tape k n × X → ℂ) : 0 ≤ density f :=
  Finset.sum_nonneg fun _ _ => ray_nonneg _

namespace Paid

theorem trace (h : Paid P U A t) (i : Fin (q+1)) :
    (density (P.state U i)).trace.re ≤ 1 := by
  obtain ⟨D⟩ := h.split
  rw [density_weight,D.weight_eq]
  exact h.normalized

theorem moment (h : Paid P U A t) (ht : t^2 < 1) (i : Fin (q+1)) :
    Moment (density (P.state U i)) A t := by
  intro u v c d hcd
  obtain ⟨b,z,hz,hb,H⟩ := h.bound
  obtain ⟨D⟩ := H u v
  have ha := u.represent_pos (Signed.probe_positive v hcd ht).inv.posSemidef
  rw [Signed.price,density_test]
  refine (energy_mono (kron_mono (power_positive ha) (D.lower i)) _).trans
    ((D.telescope hz ha (D.tilted hcd ht) i).trans (Real.exp_le_exp.mpr ?_))
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hz)) hb

theorem source_moment (h : Paid P U A t) (ht : t^2 < 1) (i : Fin (q+1)) (e : Bit) :
    Moment (((sieve k e).words i.val).push (density (P.state U i))) A t := by
  intro u v c d hcd
  obtain ⟨b,z,hz,hb,H⟩ := h.bound
  obtain ⟨D⟩ := H u v
  have ha := u.represent_pos (Signed.probe_positive v hcd ht).inv.posSemidef
  have hp := ((sieve k e).pull_positive ha.nonneg).posSemidef
  rw [Shadow.charge]
  change Signed.price _ (((sieve k e).words i.val).pull
    (wordPower i.val (u.represent (Signed.probe v c d t)⁻¹))) ≤ _
  rw [Shadow.words_power,Signed.price,density_test]
  refine (energy_mono (kron_mono (power_positive hp) (D.lower i)) _).trans
    ((D.telescope hz hp ?_ i).trans (Real.exp_le_exp.mpr ?_))
  · intro s
    have hl := zero_le_one.trans (D.lower s.succ)
    exact (Iso.back_mono _ (kron_mono_left hl.posSemidef (sieve_probe u v e hcd ht))).trans
      (D.step s)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hz)) hb

end Paid

end QuantumSwitch.Accuracy.Optimal.Directional
