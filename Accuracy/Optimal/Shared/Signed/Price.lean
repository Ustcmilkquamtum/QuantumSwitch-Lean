import Accuracy.Optimal.Shared.Signed.Probe

/-! # Trace accounting for positive inputs and subnormalized ensembles -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Lower Lower.Frame Moments Precision Gaussian

variable {X I : Type} [Fintype X] [Fintype I]

def price (ρ H : CMatrix X) := (ρ*H).trace.re

theorem price_one [DecidableEq X] (ρ : CMatrix X) : price ρ 1 = ρ.trace.re := by
  rw [price,Matrix.mul_one]

theorem price_add (ρ A B : CMatrix X) : price ρ (A+B) = price ρ A + price ρ B := by
  rw [price,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  rfl

theorem price_smul (ρ A : CMatrix X) (s : ℝ) : price ρ (s • A) = s * price ρ A := by
  rw [price,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rfl

theorem price_sum (ρ : CMatrix X) (A : I → CMatrix X) :
    price ρ (∑ i, A i) = ∑ i, price ρ (A i) := by
  simp only [price,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

theorem sum_price [DecidableEq X] {ρ H : CMatrix X} (hp : 0 ≤ H) {σ : I → CMatrix X} (hσ : ∑ i, σ i ≤ ρ) :
    ∑ i, price (σ i) H ≤ price ρ H := by
  have he := (sub_nonneg.mpr hσ).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt H)
  have hn : 0 ≤ ((CFC.sqrt H)ᴴ * (ρ-∑ i, σ i) * CFC.sqrt H).trace.re :=
    (Complex.le_def.mp he.trace_nonneg).1
  rw [(CFC.sqrt_nonneg H).posSemidef.isHermitian.eq,Matrix.trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self H hp,Matrix.trace_mul_comm,Matrix.sub_mul,Matrix.trace_sub,
    Matrix.sum_mul,Matrix.trace_sum,Complex.sub_re,Complex.re_sum] at hn
  exact sub_nonneg.mp hn

theorem price_sum_le {ρ : CMatrix X} {A : I → CMatrix X} {b : ℝ} (h : ∀ i, price ρ (A i) ≤ b) :
    price ρ (∑ i, A i) ≤ (Fintype.card I:ℝ)*b := by
  rw [price_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
