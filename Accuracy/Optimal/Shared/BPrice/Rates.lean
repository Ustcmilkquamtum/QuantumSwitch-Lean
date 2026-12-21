import Accuracy.Optimal.Shared.BPrice.RefBill
import Accuracy.Optimal.Shared.BPrice.Grid

/-! # From a fresh two-index block to both local norm estimates -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

def LocalGrid : Prop :=
  ∀ f : Pair k → S.Evidence C a → ℂ,
    (∀ p, (S.law C a F).filtration.Past (atB s) (f p)) →
    grid (tab S C a e s) f ≤ 2 / (k:ℝ) *
      ((∑ j, testLine (S.Bline C a 0 s) (fun y => f (y,j))) +
        ∑ y, testLine (S.Bline C a 1 s) (fun j => f (y,j)))

def sectionAt (v : Pair k → Pair k → S.Evidence C a → ℂ)
    (u p : Pair k) := v (u.1,p.1) (u.2,p.2)

theorem section_total (v : Pair k → Pair k → S.Evidence C a → ℂ) :
    (∑ u, ((∑ j, testLine (S.Bline C a 0 s) (fun y => sectionAt S C a v u (y,j))) +
        ∑ y, testLine (S.Bline C a 1 s) (fun j => sectionAt S C a v u (y,j)))) =
      S.columnBill C a s v := by
  rw [Finset.sum_add_distrib]
  simp only [sectionAt,Setting.columnBill,Setting.atX,Setting.atY,testPair,Fintype.sum_prod_type]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable (h : LocalGrid S C a e s F)
include h

theorem double_base (v : Pair k → Pair k → S.Evidence C a → ℂ)
    (hv : ∀ l m, (S.law C a F).filtration.Past (atB s) (v l m)) :
    weight (∑ l, ∑ m, S.atomB C a c e s l m *ᵥ v l m) ≤
      144 * (2/k * S.columnBill C a s v) := by
  apply (row_charge S C a c e s v).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← section_total,Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => h (sectionAt S C a v u) (fun _ => hv _ _)

theorem double (v : Pair k → Pair k → S.Evidence C a → ℂ)
    (hv : ∀ l m, (S.law C a F).filtration.Past (atB s) (v l m)) :
    weight (((k:ℂ)⁻¹)^2 • ∑ l, ∑ m, S.atomB C a c e s l m *ᵥ v l m) ≤
      288 / (k:ℝ)^5 * S.columnBill C a s v := by
  rw [weight_scale,norm_pow,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (double_base S C a c e s F h v hv)
    (sq_nonneg _)).trans_eq ?_
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp
  ring

theorem single (v : Pair k → S.Evidence C a → ℂ)
    (hv : ∀ l, (S.law C a F).filtration.Past (atB s) (v l)) :
    weight ((k:ℂ)⁻¹ • ∑ l, S.rowB C a c e s l *ᵥ v l) ≤
      288 / (k:ℝ)^4 * S.sideBill C a s v := by
  rw [refLift_sum,smul_smul,← sq]
  refine (double S C a c e s F h (refLift S C a v) (refLift_past S C a s v F hv)).trans_eq ?_
  rw [ref_bill]
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
