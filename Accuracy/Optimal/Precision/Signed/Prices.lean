import Accuracy.Optimal.Precision.Signed.Common
import Accuracy.Optimal.Precision.Signed.Output

/-! # The physical A tape satisfies the uniform price bound -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

theorem prices [NeZero K] {c B : ℝ} (hc : 0 < c) : Prices K c B := by
  let A := rate K c B
  refine ⟨max 1 (amount A),le_max_left _ _,⌈32*B^2⌉₊,?_⟩
  intro k q _ hk hL S _ hB C a p I i j hij
  obtain ⟨P,hP,hdom,hP'⟩ := common (large_rate K c B) (one_load hL) hij I
  refine ⟨P,hP,hdom,Film.mass_le ?_⟩
  intro w
  obtain ⟨M⟩ := experiment_of_comb C
  rw [lifted_cost S a p P w]
  have hk' : 32*B^2 ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  refine (fixed_cost S a M p P w).trans ?_
  refine (hP' _ (process_weight S a M (World.frames w) p (w (World.A K))).le
    (fun J => process_moment a M (World.frames w) p (w (World.A K)) hc hk' hL S hB J)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
