import Accuracy.Optimal.Precision.DirectedRows
import Accuracy.Optimal.Moments.SignMark

/-! # The exact amplitude of a directed test on the A tape -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Shared
variable (K : ℕ) (B : ℝ) (I : Finset (Fin q)) (c e : Bit)
  (x : Fin k) (v : Fin k → ℂ) (i j : Fin k)

theorem aUnit_single (y : Fin k) :
    aUnit K B c e (x,y) (i,j) =
      fee K B • Matrix.single (some (c,x,i) : Release k) (some (e,y,j)) (1:ℂ) := by
  ext u w
  rcases u with _|⟨a,p,r⟩ <;> rcases w with _|⟨d,h,s⟩ <;>
    simp [aUnit,aProbe,expose,move,unit,Matrix.single_apply,ite_and]
  split_ifs <;> first | rfl | grind

theorem site_collect (s : Fin q) :
    ∑ y, conj (v y) • atSite s (aUnit K B c e (x,y) (i,j)) =
      fee K B • atSite s (mark c e x v i j) := by
  ext u w
  simp only [aUnit_single,Moments.mark,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    atSite_entry,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem map_collect (X : Register) :
    ∑ y, conj (v y) • (∑ s ∈ I,
      atSite s (aUnit K B c e (x,y) (i,j)) ⊗ₖ (1 : CMatrix X)) =
        fee K B • Parity.sectionOp I X c e x v i j := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  ext u w
  simp only [Parity.sectionOp,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hh := congrArg (fun A => A u.1 w.1) (site_collect K B c e x v i j s)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
  simpa only [Finset.sum_mul,mul_assoc] using congrArg (· * (1 : CMatrix X) u.2 w.2) hh

end QuantumSwitch.Accuracy.Optimal.Precision
