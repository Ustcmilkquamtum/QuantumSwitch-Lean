import Accuracy.Optimal.Precision.Readout
import Accuracy.Optimal.Moments.SignWeight

/-! # Prices for a subset of marks with an unrestricted derivative -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
variable {X Y : Register} {c e : Bit}
namespace Readout
open Parity
variable (J : Readout k X) (I : Finset (Fin q))

def subBlock (c e : Bit) (u : Tape k q × X → ℂ) :=
  ∑ z, ∑ x, ∑ i, ∑ j,
    weight (J.apply z (sectionOp I X c e x (J.dir z) i j *ᵥ u))

theorem subBlock_le (h : c ≠ e) (u : Tape k q × X → ℂ) :
    2 * J.subBlock I c e u ≤ J.block c e u + J.block c e (color I u) := by
  simp only [subBlock,block,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mean_le (Y := J.dest z) I (section_vector I x i j (J.dir z) h u) (J.K z)

variable [NeZero k]

def sumBill (c e : Bit) (f : Basis k → Tape k q × X → ℂ) (V : Basis k) :=
  ∑ z, ∑ x, weight (J.apply z (∑ i : Fin k, ∑ j : Fin k,
    totalMark q X c e x (J.dir z) i j *ᵥ
    fun y => Haar.D (c,i) (e,j) (fun U => f U y) V))

def subBill (c e : Bit) (f : Basis k → Tape k q × X → ℂ) (V : Basis k) :=
  ∑ z, ∑ x, weight (J.apply z (∑ i : Fin k, ∑ j : Fin k,
    sectionOp I X c e x (J.dir z) i j *ᵥ
    fun y => Haar.D (c,i) (e,j) (fun U => f U y) V))

def subWord (c e : Bit) (f : Basis k → Tape k q × X → ℂ) :=
  ∫ V, J.subBill I c e f V ∂unitaryHaarMeasure

theorem d_color {f : Basis k → Tape k q × X → ℂ}
    (hf : ∀ y, Haar.Regular (fun V => f V y)) (i j : Data k) (V : Basis k) :
    (fun y => Haar.D i j (fun U => color I (f U) y) V) =
      color I (fun y => Haar.D i j (fun U => f U y) V) := by
  funext y
  simp only [color,Haar.D_mul i j (Haar.Regular.const _) (hf _),Haar.D_const,zero_mul,zero_add]

theorem subBill_le (h : c ≠ e) {f : Basis k → Tape k q × X → ℂ}
    (hf : ∀ y, Haar.Regular (fun V => f V y)) (V : Basis k) :
    2 * J.subBill I c e f V ≤ J.sumBill c e f V + J.sumBill c e (fun U => color I (f U)) V := by
  simp only [subBill,sumBill,Finset.mul_sum,← Finset.sum_add_distrib,d_color I hf]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ => ?_
  apply mean_le (X := X) (Y := J.dest z) I _ (J.K z)
  simp only [Finset.smul_sum,section_vector I x _ _ (J.dir z) h,map_sum,
    Finset.sum_add_distrib]

end Readout

end QuantumSwitch.Accuracy.Optimal.Precision
