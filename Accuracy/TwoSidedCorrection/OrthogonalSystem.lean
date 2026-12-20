import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Finite operator sums with orthogonal projection coefficients

Completeness on a specified subspace is verified by a trace equality.
The ambient space may have an orthogonal complement of any dimension.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix Finset
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {ι α : Type*} [Fintype α] [DecidableEq α] {I : Finset ι} {P : ι → Matrix α α ℂ}

structure OrthogonalSystem (I : Finset ι) (P : ι → Matrix α α ℂ) : Prop where
  adjoint : ∀ i ∈ I, (P i)ᴴ = P i
  square : ∀ i ∈ I, P i * P i = P i
  orthogonal : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → P i * P j = 0

def spectral (I : Finset ι) (P : ι → Matrix α α ℂ) (f : ι → ℂ) :=
  ∑ i ∈ I, f i • P i

omit [Fintype α] [DecidableEq α] in
theorem spectral_const (z : ℂ) : spectral I P (fun _ => z) = z • ∑ i ∈ I, P i :=
  Finset.smul_sum.symm

omit [Fintype α] [DecidableEq α] in
theorem spectral_sub (f g : ι → ℂ) :
    spectral I P (fun i => f i - g i) = spectral I P f - spectral I P g := by
  simp only [spectral, sub_smul, sum_sub_distrib]

omit [Fintype α] [DecidableEq α] in
theorem spectral_add (f g : ι → ℂ) :
    spectral I P (fun i => f i + g i) = spectral I P f + spectral I P g := by
  simp only [spectral, add_smul, sum_add_distrib]

omit [Fintype α] [DecidableEq α] in
theorem spectral_scale (z : ℂ) (f : ι → ℂ) :
    spectral I P (fun i => z * f i) = z • spectral I P f := by
  simp only [spectral, Finset.smul_sum, smul_smul]

namespace OrthogonalSystem

variable (h : OrthogonalSystem I P)

include h

omit [DecidableEq α] in
theorem spectral_adjoint (f : ι → ℂ) :
    (spectral I P f)ᴴ = spectral I P (fun i => star (f i)) := by
  rw [spectral, Matrix.conjTranspose_sum]
  exact sum_congr rfl fun i hi => by rw [conjTranspose_smul, h.adjoint i hi]

omit [DecidableEq α] in
theorem spectral_left (f : ι → ℂ) {j : ι} (hj : j ∈ I) :
    spectral I P f * P j = f j • P j := by
  classical
  rw [spectral, Matrix.sum_mul, sum_eq_single_of_mem j hj, Matrix.smul_mul, h.square j hj]
  exact fun i hi hij => by rw [Matrix.smul_mul, h.orthogonal i hi j hj hij, smul_zero]

omit [DecidableEq α] in
theorem spectral_right (f : ι → ℂ) {j : ι} (hj : j ∈ I) :
    P j * spectral I P f = f j • P j := by
  classical
  rw [spectral, Matrix.mul_sum, sum_eq_single_of_mem j hj, Matrix.mul_smul, h.square j hj]
  exact fun i hi hij => by rw [Matrix.mul_smul, h.orthogonal j hj i hi hij.symm, smul_zero]

omit [DecidableEq α] in
theorem spectral_mul (f g : ι → ℂ) :
    spectral I P f * spectral I P g = spectral I P (fun i => f i * g i) := by
  conv_lhs => rhs; unfold spectral
  rw [Matrix.mul_sum]
  exact sum_congr rfl fun i hi => by rw [Matrix.mul_smul, h.spectral_left f hi, smul_smul,
    mul_comm]

theorem spectral_pow_succ (f : ι → ℂ) (n : ℕ) :
    spectral I P f ^ (n+1) = spectral I P (fun i => f i ^ (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, h.spectral_mul]
    simp only [pow_succ]

omit [DecidableEq α] in
theorem sum_adjoint : (∑ i ∈ I, P i)ᴴ = ∑ i ∈ I, P i := by
  rw [Matrix.conjTranspose_sum]
  exact sum_congr rfl h.adjoint

omit [DecidableEq α] in
theorem sum_square : (∑ i ∈ I, P i) * (∑ i ∈ I, P i) = ∑ i ∈ I, P i := by
  simpa only [spectral_const, one_smul, mul_one] using h.spectral_mul (fun _ => 1) (fun _ => 1)

omit [DecidableEq α] in
theorem resolution {Q : Matrix α α ℂ} (hq : Qᴴ = Q) (hQ : Q * Q = Q)
    (hs : ∀ i ∈ I, Q * P i = P i) (ht : ∑ i ∈ I, (P i).trace = Q.trace) :
    ∑ i ∈ I, P i = Q := by
  let A := ∑ i ∈ I, P i
  have h₁ : Q * A = A := by
    unfold A
    rw [Matrix.mul_sum]
    exact sum_congr rfl hs
  have h₂ : A * Q = A := by
    have ha : Aᴴ = A := h.sum_adjoint
    simpa only [conjTranspose_mul, ha, hq] using congrArg Matrix.conjTranspose h₁
  have hp : (Q - A).PosSemidef := by
    have ha : Aᴴ = A := h.sum_adjoint
    have hh : A * A = A := h.sum_square
    have h₀ := posSemidef_conjTranspose_mul_self (Q - A)
    rwa [conjTranspose_sub, hq, ha, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ,
      h₁, h₂, hh, sub_self, sub_zero] at h₀
  have hz : (Q - A).trace = 0 := by
    unfold A
    rw [Matrix.trace_sub, Matrix.trace_sum, ht, sub_self]
  exact (sub_eq_zero.mp (hp.trace_eq_zero_iff.mp hz)).symm

end OrthogonalSystem

end

end QuantumSwitch.Accuracy.TwoSided
