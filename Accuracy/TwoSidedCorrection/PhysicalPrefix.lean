import Accuracy.TwoSidedCorrection.PhysicalLive
import Accuracy.TwoSidedCorrection.LogicalOne

/-!
# Physical decomposition of the branch with control one

Once the private early Kraus word is fixed, the preparation uses only
the visible registers and the last block is exactly one live run with
the other n inputs purified. Receiver calls are moved separately.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial Ports
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T E σ r : Type} {n k L : ℕ} [Fintype T] [Fintype E] [Fintype σ] [Fintype r]
  [DecidableEq T] [DecidableEq E] [DecidableEq σ] [DecidableEq r] [Nonempty T]
  {χ : Matrix σ r ℂ} {H : Blocks T σ} {h μ b : ℝ}

set_option synthInstance.maxSize 4096 in
theorem preparation_sample (m : ResourceMoments χ H h μ) (hb : MomentRate h μ (L : ℝ)⁻¹ b)
    (hs : gramCoefficient b * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (V : Matrix (T × E) T ℂ) (e : Words n E) :
    withPorts σ r (spectator T (spectator (Late n T E) (selectWord T e))) *
      preparation χ H (earlyAverage n L T E (Late n T E)) * combinedInput n V * addUnit T =
    withPorts σ r (spectator T (writeLate n T (lateVector n V))) *
      preparation χ H (earlyAverage n L T Unit Unit) * single T (sample V e) := by
  rw [← early_natural m hb hs hL hn (eraseWord (Late n T E) e) (selectWord_frame e),
    Matrix.mul_assoc _ _ (combinedInput n V), Matrix.mul_assoc, input_sample,
    ← Matrix.mul_assoc, early_natural m hb hs hL hn (newLate n (lateVector n V))
      (writeLate_frame (lateVector n V))]

set_option synthInstance.maxSize 4096 in
theorem prefix_sample (m : ResourceMoments χ H h μ) (hb : MomentRate h μ (L : ℝ)⁻¹ b)
    (hs : gramCoefficient b * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (V : Matrix (T × E) T ℂ) (e : Words n E) :
    withPorts σ r (spectator T (spectator (LateOutput n T E) (selectWord T e))) *
      prefixOp n L χ H V =
    rotation H r (attach (Visible n T) (lateSelect n T E)) *
      withPorts σ r (livePhysical n V) *
      preparation χ H (earlyAverage n L T Unit Unit) * single T (sample V e) := by
  have hp := preparation_sample m hb hs hL hn V e
  rw [prefixOp]
  simp only [← Matrix.mul_assoc]
  rw [rotation_natural H _ (attach_record (lateSelect n T E) (selectWord T e)),
    Matrix.mul_assoc _ _ (withPorts σ r (attach (Early n T E) (parallel (Late n T E) V))),
    withPorts_mul, attach_record, ← withPorts_mul, ← livePhysical_eq, ← withPorts_mul]
  simp only [Matrix.mul_assoc] at hp ⊢
  rw [hp]

set_option synthInstance.maxSize 4096 in
theorem encoded_sample {c : ℝ} (R : Readout T k (L : ℝ)⁻¹ c)
    (hs : gramCoefficient (8192 * c ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (V : Matrix (T × E) T ℂ) (e : Words n E) :
    spectator (Label k T × Words (k+1) T) (spectator (LateOutput n T E) (selectWord T e)) *
      encodedOne n L R V =
    liftRead (FinalSpare n T E) (Words (k+1) T) R.F *
      (rotation (block R.H) (Words (k+1) T) (attach (Visible n T) (lateSelect n T E)) *
      withPorts (Words (k+1) T) (Words (k+1) T) (livePhysical n V) *
      preparation R.χ (block R.H) (earlyAverage n L T Unit Unit) * single T (sample V e)) := by
  rw [encodedOne, ← Matrix.mul_assoc, liftRead_spectator, Matrix.mul_assoc,
    prefix_sample R.moments R.rate hs hL hn V e]

end

end QuantumSwitch.Accuracy.TwoSided.Program
