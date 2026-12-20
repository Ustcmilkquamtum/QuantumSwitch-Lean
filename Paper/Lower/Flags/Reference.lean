import Paper.Lower.Flags.Noise
import QIT.Core.Pure
import QIT.States.TraceNorm.Variational

/-!
# Reference-first output kernels and the operational observable inequality
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R]

def withRef (M : MatrixMap X Y) (z : R × X → ℂ) : CMatrix (R × Y) :=
  Matrix.of fun u v => M (Matrix.of fun x x' => z (u.1,x) * conj (z (v.1,x'))) u.2 v.2

def expect (M : MatrixMap X Y) (z : R × X → ℂ) (K : CMatrix (R × Y)) : ℝ :=
  ((withRef M z * K).trace).re

def input (z : R × X → ℂ) (hz : weight z = 1) : PureVector (X × R) where
  amp := fun p => z p.swap
  trace_rankOne_eq_one := by
    have h := overlap_self (fun p : X × R => z p.swap)
    rw [weight_swap,hz,Complex.ofReal_one] at h
    simpa [Matrix.trace,rankOneMatrix_apply,overlap,mul_comm] using h

theorem withRef_eq (M : MatrixMap X Y) {z : R × X → ℂ} (hz : weight z = 1) :
    withRef M z =
      (MatrixMap.kron M (Channel.idChannel R).map (input z hz).state.matrix).submatrix
        (Equiv.prodComm R Y) (Equiv.prodComm R Y) := by
  ext ⟨r,i⟩ ⟨s,j⟩
  rw [submatrix_apply, MatrixMap.kron_idChannel_apply_slice]
  rfl

theorem submatrix_trace {A B : Type} [Fintype A] [Fintype B]
    (e : B ≃ A) (M : CMatrix A) (K : CMatrix B) :
    (M.submatrix e e * K).trace = (M * K.submatrix e.symm e.symm).trace := by
  rw [Matrix.trace,Matrix.trace]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp

theorem submatrix_contraction {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (e : B ≃ A) (K : CMatrix A) (hk : Kᴴ*K ≤ 1) :
    (K.submatrix e e)ᴴ * K.submatrix e e ≤ 1 := by
  have h := (Matrix.le_iff.mp hk).submatrix e
  rw [conjTranspose_submatrix,submatrix_mul_equiv,Matrix.le_iff]
  rwa [submatrix_sub,Pi.sub_apply,Pi.sub_apply,submatrix_one_equiv] at h

theorem expect_close {Φ Ψ : Channel X Y} {ε : ℝ}
    (h : CompleteBound Φ Ψ ε) {z : R × X → ℂ} (hz : weight z = 1)
    {K : CMatrix (R × Y)} (hk : Kᴴ*K ≤ 1) :
    |expect Φ.map z K - expect Ψ.map z K| ≤ 2*ε := by
  let e := Equiv.prodComm R Y
  let M := fun (F : Channel X Y) =>
    MatrixMap.kron F.map (Channel.idChannel R).map (input z hz).state.matrix
  have ht : (1/2 : ℝ) * traceNorm (M Φ - M Ψ) ≤ ε := h R (input z hz).state
  have hv := traceNorm_variational_contraction_abs_trace_le (M Φ-M Ψ) _
    (submatrix_contraction e.symm K hk)
  rw [expect,expect,withRef_eq Φ.map hz,withRef_eq Ψ.map hz,
    submatrix_trace,submatrix_trace,← Complex.sub_re,← Matrix.trace_sub,← Matrix.sub_mul]
  exact (Complex.abs_re_le_norm _).trans (hv.trans (by linarith only [ht]))

end

end QuantumSwitch.Paper.Lower.Flags
