import Accuracy.Optimal.Precision.TestProbe
import Accuracy.Optimal.Precision.ResponseChange

/-!
# The Y-filtered B mark at a fixed private history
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

open Moments

def traceRatio (Q : CMatrix (Fin k)) : ℂ := ((k : ℂ) / Q.trace)^2

def bProbe (Q : CMatrix (Fin k)) (c d : Bit) (l m : Pair k) :=
  expose ((3 * traceRatio Q) • move c d (columnUnit l ⊗ₖ columnUnit m))

def bearing (Q : CMatrix (Fin k)) (c d : Bit) (l m : Pair k) :=
  traceRatio Q • move c d (columnUnit l ⊗ₖ (Q * columnUnit m * Q))

theorem pull_filter {Q : CMatrix (Fin k)} (h : Qᴴ = Q) (c d : Bit) (l m : Pair k) :
    Iso.back (successB Q none) ((3 * traceRatio Q) • move c d
      (columnUnit l ⊗ₖ columnUnit m)) = bearing Q c d l m := by
  rw [Iso.back,successB,ite_eq_right (by decide),filterY,Matrix.conjTranspose_smul,
    groups_adjoint,Matrix.conjTranspose_kronecker,h,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    groups_move,move_groups,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,smul_smul,bearing]
  congr 1
  rw [Complex.star_def,conj_bell]
  calc
    _ = (bell 3 * bell 3) * 3 * traceRatio Q := by ring
    _ = _ := by rw [bell_sq]; norm_num

theorem pull_bProbe [NeZero k] {K R : ℕ} (D : Bank k K) (c d : Bit) (l m : Pair k)
    (V : BankValue k K R) :
    (Setting.routeB D R).pull (bProbe D.By c d l m) V =
      (Matrix.fromBlocks (bearing D.By c d l m) 0 0 (0 : CMatrix Unit)) ⊗ₖ V D := by
  rw [Setting.pull_B,bProbe,expose_none]
  simp only [zero_smul,Finset.sum_const_zero,add_zero,zero_add,testEffect]
  rw [shutter_kept,expose_some,keepRaw_back,pull_filter]
  exact (D (byKey K)).alive.proj.isSelfAdjoint

theorem bearing_payload (Q : CMatrix (Fin k)) (c d : Bit) (l m : Pair k)
    (u v : Code k K) (i j : Fin k) :
    overlap (payloadB k K u i) (after (bearing Q c d l m) (payloadB k K) v j) =
      bearing Q c d l m (u.2.2.1,xy u.2.1 u.2.2.2 i) (v.2.2.1,xy v.2.1 v.2.2.2 j) := by
  simp [payloadB,after,overlap,ket,Matrix.mulVec,dotProduct]

theorem filter_entry (Q : CMatrix (Fin k)) (m : Pair k) (x y : Fin k) :
    (Q * columnUnit m * Q) x y = Q x m.1 * Q m.2 y := by
  simp [Matrix.mul_apply,columnUnit,unitEntry,Prod.ext_iff,ite_and]

theorem column_here (m : Pair k) : columnUnit m m.1 m.2 = 1 := by
  simp [columnUnit,unitEntry]

theorem traceRatio_pull [NeZero k] {Q : CMatrix (Fin k)} (ht : Q.trace ≠ 0) :
    (k:ℂ)⁻¹ * (k:ℂ)⁻¹ * traceRatio Q *
      (∑ m : Pair k, (Q * columnUnit m * Q) m.1 m.2) = 1 := by
  simp only [Fintype.sum_prod_type,filter_entry,← Finset.mul_sum,← Finset.sum_mul]
  have he : (∑ i, Q i i) = Q.trace := rfl
  rw [he,traceRatio]
  have hk : (k:ℂ) ≠ 0 := NeZero.ne _
  field_simp

end QuantumSwitch.Accuracy.Optimal.Precision
