import Accuracy.Optimal.Precision.Signed.Term

/-! # An exponential estimate for the entire rephased chain -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable (P : Chain k q) (U : Basis k)

structure Account (u v : Axes k) (γ b z : ℝ) where
  balance : ∀ i, CMatrix (P.X i)
  lower : ∀ i, 1 ≤ balance i
  start : energy (balance 0) P.start ≤ Real.exp b
  step : ∀ s : Fin q, P.back s U (test u v γ) (balance s.succ) ≤
    (1+z) • balance s.castSucc
  cross : ∀ (s : Fin q) (i j : Data k), i.1 ≠ j.1 →
    P.back s U (u.unitOp i j) (balance s.succ) = 0

variable {P U} {u v : Axes k} {γ b z t : ℝ} {c d : Bit}

namespace Account

def paint (H : Account P U u v γ b z) (I : Finset (Fin q)) :
    Account (Parity.twist I P) U u v γ b z where
  balance := H.balance
  lower := H.lower
  start := H.start
  step s := by
    rw [Parity.back,invariant]
    exact H.step s
  cross s i j hij := by
    rw [Parity.back,Parity.rotate_unit,Chain.back_smul,H.cross s i j hij,smul_zero]
    rfl

theorem tilted (H : Account P U u v (gain t) b z) (h : c ≠ d) (ht : t^2 < 1)
    (s : Fin q) :
    P.back s U (u.represent (Signed.probe v c d t)⁻¹) (H.balance s.succ) ≤
      (1+z) • H.balance s.castSucc := by
  rw [probe_inv u v h ht,Chain.back_add]
  refine (le_of_eq (add_eq_left.mpr ?_)).trans (H.step s)
  rw [u.place_units,Chain.back_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Chain.back_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Chain.back_smul]
  by_cases hij : i.1 = j.1
  · rw [cross_zero v h i j hij,zero_smul]
  rw [H.cross s i j hij,smul_zero]

theorem telescope (H : Account P U u v γ b z) (hz : 0 ≤ z) {A : CMatrix (Release k)}
    (ha : A.PosSemidef)
    (h : ∀ s : Fin q, P.back s U A (H.balance s.succ) ≤ (1+z) • H.balance s.castSucc)
    (i : Fin (q+1)) :
    energy (power i.val A ⊗ₖ H.balance i) (P.state U i) ≤ Real.exp (b+i.val*z) := by
  induction i using Fin.induction with
  | zero =>
    refine (P.energy_zero U A (H.balance 0)).le.trans (H.start.trans_eq ?_)
    simp
  | succ s ih =>
    rw [P.state_mulVec,energy_pull,P.back_lift]
    refine (energy_mono (kron_mono (power_positive ha) (h s)) _).trans ?_
    rw [Matrix.kronecker_smul,energy_scalar]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    rw [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,
      show b + (s.val+1:ℝ)*z = z + (b+s.val*z) by ring,Real.exp_add z]
    exact mul_le_mul_of_nonneg_right ((add_comm (1:ℝ) _).le.trans (Real.add_one_le_exp _))
      (Real.exp_pos _).le

theorem signed (H : Account P U u v (gain t) b z) (h : c ≠ d) (ht : t^2 < 1)
    (hz : 0 ≤ z) :
    energy (wordPower q (u.represent (Signed.probe v c d t)⁻¹) ⊗ₖ (1 : CMatrix P.Last))
      (P.run U) ≤ Real.exp (b+q*z) := by
  have ha := u.represent_pos (Signed.probe_positive v h ht).inv.posSemidef
  exact (energy_mono (kron_mono (power_positive ha) (H.lower (Fin.last q))) _).trans
    (H.telescope hz ha (H.tilted h ht) (Fin.last q))

end Account


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
