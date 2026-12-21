import Accuracy.Optimal.Precision.Signed.Sectors
import Accuracy.Optimal.Precision.Signed.Absorb

/-! # Recovering the two tests after a physical A call -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable (G : Geometry k) (O : Angles k K) (V : Basis k) (b : Tag K) (r c : Bit)

theorem recovered (C : Fin K → CMatrix (Pair k)) (a : Tag K)
    (δ : ℂ) (L : Bit → CMatrix (Pair k)) (U : Face k) (p s : Pair k) :
    overlap (rotated G U c p) (Iso.back (testA G C a δ) (groups L) *ᵥ rotated G U c s) =
      ‖δ‖^2 • Iso.back (C (angle a c) * U.valᴴ) (L c) p s := by
  rw [Iso.back,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,adjoint_pair,
    Matrix.conjTranspose_conjTranspose]
  rw [overlap,Fintype.sum_prod_type]
  simp only [groups_vec,testA_recover]
  rw [Finset.sum_eq_single c]
  · generalize C (angle a c) * U.valᴴ = M
    have he : ((‖δ‖^2:ℝ) : ℂ) = star δ * δ := by
      rw [mul_comm,← starRingEnd_apply,Complex.mul_conj,Complex.sq_norm]
    simp only [ite_true,Matrix.mulVec,dotProduct,map_mul,Iso.back,Matrix.mul_apply,
      Matrix.conjTranspose_apply,starRingEnd_apply,Complex.real_smul,he]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · intro d _ h
    simp [h]
  · simp

theorem bill_test (C : Fin K → CMatrix (Pair k)) (a : Tag K)
    (δ : ℂ) (L : Bit → CMatrix (Pair k)) :
    bill G O (Iso.back (testA G C a δ) (groups L)) b r c =
      ‖δ‖^2 • receipt r (L c) (C (angle a c) * (O (angle b c)).valᴴ) := by
  ext x y
  simp only [bill,receipt,foldPair,Matrix.smul_apply,Matrix.sum_apply,Matrix.of_apply,
    Matrix.submatrix_apply,payloadA,recovered,← Finset.smul_sum]
  rw [smul_comm]

theorem bill_difference (A B : CMatrix (Record k)) (s t : ℝ) :
    bill G O (s • A - t • B) b r c =
      s • bill G O A b r c - t • bill G O B b r c := by
  ext
  simp only [bill,Matrix.smul_apply,Matrix.sum_apply,Matrix.of_apply,Matrix.sub_apply,
    Matrix.sub_mulVec,← Complex.coe_smul,Matrix.smul_mulVec,overlap_sub_right,overlap_smul_right,
    Finset.sum_sub_distrib,← Finset.mul_sum,smul_eq_mul]
  ring


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
