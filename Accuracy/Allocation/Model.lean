import Accuracy.Allocation.Transfer

/-!
# The physical identities for the marked-call families

All early tests are quantified over the number of erasures before the
marked call. They are independent of later outcomes. Factoring out the
private change of basis is simultaneous over the whole matrix ball.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}

def factorized (C : Layout I T) (W : CMatrix (Pair I) → SlotsMap I T H) : Prop :=
  ∃ R : ∀ (_ : Color) (j : H.J), Retained I (H.m j),
    ∀ Z, ‖Z‖ ≤ 1/2 → ∀ c j, h C (W Z) c j =
      ((1 : CMatrix (Pair I)) ⊗ₖ power (H.m j) (L Z)) * R c j

structure PhysicalProperties (C : Layout I T) (Q : SlotsMap I T H)
    (Z : CMatrix (Pair I)) (M N : ℕ) (p : ℝ) : Prop where
  opened : ∀ c, ∑ j, (1 + (H.m j : ℝ) / dim I)^2 * mass (Allocation.opened C Q c j) ≤
    1000 * (N : ℝ)
  inserted : ∀ b c, ∑ j, (1 + (H.m j : ℝ) / dim I)^2 * mass (Allocation.inserted C Q b c j) ≤
    1000 * (N : ℝ)
  replacement : ∀ b, ∑ j, (1 + (H.m j : ℝ) / dim I)^2 * mass (Allocation.replacement C Q b j) ≤
    1000 * (N : ℝ)
  late : ∑ j, (Allocation.late (H.r j) (H.u j) Z * Allocation.opened C Q 1 j *
    (Allocation.opened C Q 0 j)ᴴ).trace = 0
  cut : ∀ (B : ∀ r : ℕ, CMatrix (I × Words r (Letter I))) b c,
    ∑ j, (extend (H.u j) (B (H.r j)) * Allocation.inserted C Q b c j *
      (Allocation.inserted C Q b c j)ᴴ).trace =
    ∑ j, (averaged (extend (H.u j) (B (H.r j))) * Allocation.replacement C Q b j *
      (Allocation.replacement C Q b j)ᴴ).trace
  tilted : ∀ c, ∑ j, 2^(H.m j) * mass (a C Q c j) ≤ 8 * Real.exp (8 * M * p)

end QuantumSwitch.Accuracy.Allocation
