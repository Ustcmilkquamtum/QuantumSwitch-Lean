import Accuracy.TwoSidedCorrection.FixedAmplitude
import Accuracy.TwoSidedCorrection.ReadoutLift

/-!
# The program prefix before the physical readout

We use isometry of the prepared map on the whole program input, rather
than just the particular program vector used in the overlap.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial Ports
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T E α β σ r : Type} [Fintype T] [Fintype E] [Fintype α] [Fintype β]
  [Fintype σ] [Fintype r] [DecidableEq T] [DecidableEq E] [DecidableEq α] [DecidableEq β]
  [DecidableEq σ] [DecidableEq r]

omit [Fintype α] [DecidableEq σ] in
theorem iso_mul {A : Matrix β α ℂ} {B : Matrix σ β ℂ} (hb : Bᴴ * B = 1) (ha : Aᴴ * A = 1) :
    (B * A)ᴴ * (B * A) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hb, Matrix.one_mul, ha]

omit [Fintype α] [DecidableEq β] in
theorem ports_iso {V : Matrix (T × β) (T × α) ℂ} (hv : Vᴴ * V = 1) :
    (withPorts σ r V)ᴴ * withPorts σ r V = 1 := by
  rw [withPorts_adjoint, withPorts_mul, hv, withPorts_one]

theorem rotation_iso {χ : Matrix σ r ℂ} {H : Blocks T σ} {h μ : ℝ}
    (m : ResourceMoments χ H h μ) {p : Matrix (T × α) (T × α) ℂ} (hp : pᴴ = p) :
    (rotation H r p)ᴴ * rotation H r p = 1 := by
  have h₀ : (withPorts σ r p)ᴴ = withPorts σ r p := by rw [withPorts_adjoint, hp]
  exact (rotation_unitary _ _ m.hermitian h₀).1

abbrev Spare (n : ℕ) (T E : Type) := Late n T E × Early n T E
abbrev LiveSpare (n : ℕ) (T E : Type) := (E × Late n T E) × Early n T E

set_option synthInstance.maxSize 4096 in
instance liveDecidable {n : ℕ} : DecidableEq (LiveSpare n T E) :=
  inferInstanceAs (DecidableEq ((E × Late n T E) × Early n T E))

instance liveFintype {n : ℕ} : Fintype (LiveSpare n T E) :=
  inferInstanceAs (Fintype ((E × Late n T E) × Early n T E))

variable {n L : ℕ} [Nonempty T] [Nonempty E]

set_option synthInstance.maxSize 4096 in
omit [Nonempty E] in
theorem combinedInput_iso (V : Matrix (T × E) T ℂ) (hv : Vᴴ * V = 1) :
    (combinedInput n V)ᴴ * combinedInput n V = 1 :=
  spectator_isometry (iso_mul (single_isometry (earlyVector_normalized V hv))
    (ket_isometry (lateVector_normalized V hv)))

set_option synthInstance.maxSize 4096 in
omit [Nonempty E] in
theorem combinedOutput_iso (V : Matrix (T × E) T ℂ) (hv : Vᴴ * V = 1) :
    (combinedOutput n V)ᴴ * combinedOutput n V = 1 :=
  spectator_isometry (iso_mul (single_isometry (earlyVector_normalized V hv))
    (single_isometry (lateVector_normalized V hv)))

set_option synthInstance.maxSize 4096 in
def prefixOp (n L : ℕ) (χ : Matrix σ r ℂ) (H : Blocks T σ) (V : Matrix (T × E) T ℂ) :
    Matrix ((T × LiveSpare n T E × σ) × r) T ℂ :=
  let p := attach (Early n T E) (lateSelect n T E)
  let X := attach (Early n T E) (parallel (Late n T E) V)
  let C := earlyAverage n L T E (Late n T E)
  rotation H r p * withPorts σ r X * preparation χ H C * combinedInput n V * addUnit T

set_option synthInstance.maxSize 4096 in
omit [Nonempty E] in
theorem prefix_iso {χ : Matrix σ r ℂ} {H : Blocks T σ} {h μ b : ℝ}
    (m : ResourceMoments χ H h μ) (hL : 0 < L) (hn : n = earlyCount (Fintype.card T) L)
    (hb : MomentRate h μ (L : ℝ)⁻¹ b) (hs : gramCoefficient b * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2)
    (V : Matrix (T × E) T ℂ) (hv : Vᴴ * V = 1) :
    (prefixOp n L χ H V)ᴴ * prefixOp n L χ H V = 1 := by
  unfold prefixOp
  apply iso_mul _ addUnit_iso
  apply iso_mul _ (combinedInput_iso V hv)
  apply iso_mul _ (m.prepared_isometry (earlyAverage_norm hL hn) hb hs)
  apply iso_mul
  · exact rotation_iso m (by rw [attach_adjoint, lateSelect_adjoint])
  · exact ports_iso (attach_isometry (parallel_isometry hv))


set_option synthInstance.maxSize 4096 in
omit [Nonempty T] [Nonempty E] in
theorem fixed_prefix (χ : Matrix σ r ℂ) (H : Blocks T σ) (V : Matrix (T × E) T ℂ) :
    fixedAmplitude n L χ H V =
      (combinedOutput n V)ᴴ *
        ((append χ)ᴴ * (1 + correction (LiveSpare n T E) r H)) * prefixOp n L χ H V := by
  simp only [fixedAmplitude, senderAmplitude, prefixOp, Matrix.mul_assoc, LiveSpare]

end

end QuantumSwitch.Accuracy.TwoSided.Program
