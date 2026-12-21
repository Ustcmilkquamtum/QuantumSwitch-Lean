import Accuracy.Optimal.Precision.Endpoints.Top

/-! # Both endpoint vectors inherit the same exceptional probability -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

open Capture PhysicalPlan World Target

variable [NeZero k] [NeZero K] {S : Setting k K q R}
  {C : Circuit k K (2*q)} {a : Tag K} {P Q : CMatrix (Tape k q)} {H : ℝ}
  (h : S.Sector C a true 1 H P Q)

include h
theorem fit_top (b : Tag K) (c : Bit) (w : World k K) :
    Fits (plane (spectator S C a) P)
      ((S.capture C a).readTop S.G S.O b c w) ((q:ℝ)^64)⁻¹ := by
  let M := S.takeTape C a true P
  let input := S.state C a (frames w) (b,0,c)
  have h₀ : Fits M input ((q:ℝ)^64)⁻¹ :=
    ⟨(S.state_mass C a _ _).le, h.ordinary _ _⟩
  let T := ((top b).image c w)ᴴ ⊗ₖ (1 : CMatrix (Hidden k (S.privateSpace C a)))
  have ht : Bound 1 T := ((iso_bound ((top b).iso c w)).adjoint zero_le_one).tensor_right
  change Fits _ (T *ᵥ input) _
  apply h₀.move ht
  rw [plane_eq]
  change ((1 : CMatrix (Fin k)) ⊗ₖ (leftTape C (S.campaign a) P ⊗ₖ
    (1 : CMatrix (Fin k)))) * T = T * ((1 : CMatrix (WireOut k K)) ⊗ₖ
      (leftTape C (S.campaign a) P ⊗ₖ (1 : CMatrix (Fin k))))
  unfold T
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.one_mul,Matrix.mul_one]

theorem fit_ref (c : Bit) (w : World k K) :
    Fits (plane (spectator S C a) P)
      ((S.capture C a).reference S.G S.O a c w) ((q:ℝ)^64)⁻¹ := by
  rw [reference,Film.act_at]
  exact (fit_top h (0,0) c w).move (legs_bound _ _ _ _) (legs_comm _ _)


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
