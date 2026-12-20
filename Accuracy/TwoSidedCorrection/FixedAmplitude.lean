import Accuracy.TwoSidedCorrection.EarlyResource
import Accuracy.TwoSidedCorrection.LateProgram
import Accuracy.TwoSidedCorrection.Amplitude

/-!
# The common-isometry amplitude for the two explicit programs

This is (108) for a fixed isometry V. The early projection is the
specified row cutoff, and the late estimator is the clipped swap average.
The only quantitative assumptions are the sender moments and the scalar
condition ensuring the inverse square root is defined on every input.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n L : ℕ} {ι β σ r : Type} [Fintype ι] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq β] [DecidableEq σ] [DecidableEq r]

def addUnit (ι : Type) [DecidableEq ι] : Matrix (ι × Unit) ι ℂ :=
  (1 : Matrix ι ι ℂ).submatrix Prod.fst id

theorem addUnit_iso : (addUnit ι)ᴴ * addUnit ι = 1 := by
  ext x y
  by_cases hx : x = y <;> simp [addUnit, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, hx]

omit [Fintype β] [DecidableEq β] in
theorem live_addUnit (V : Matrix (ι × β) ι ℂ) : live V * addUnit ι = V := by
  ext x y
  simp [live, addUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

omit [DecidableEq β] in
theorem stripUnit (V : Matrix (ι × β) ι ℂ) (A : Matrix (ι × β) (ι × Unit) ℂ) :
    ‖A * addUnit ι - V‖ ≤ ‖A - live V‖ := by
  have h : A * addUnit ι - V = (A - live V) * addUnit ι := by
    rw [Matrix.sub_mul, live_addUnit]
  rw [h]
  exact right_contraction (opNorm_le_one_of_isometry addUnit_iso) _

def earlyVector (n : ℕ) (V : Matrix (ι × β) ι ℂ) :=
  productVector (Fin n) (choiVector V)

def combinedInput (n : ℕ) (V : Matrix (ι × β) ι ℂ) :=
  spectator ι (single (Late n ι β) (earlyVector n V) * ket (lateVector n V))

def combinedOutput (n : ℕ) (V : Matrix (ι × β) ι ℂ) :=
  spectator ι (single (β × Late n ι β) (earlyVector n V) * single β (lateVector n V))

set_option synthInstance.maxSize 1024 in
def fixedAmplitude (n L : ℕ) (χ : Matrix σ r ℂ) (H : Blocks ι σ) (V : Matrix (ι × β) ι ℂ) :
    Matrix (ι × β) ι ℂ :=
  let p := attach (Early n ι β) (lateSelect n ι β)
  let X := attach (Early n ι β) (parallel (Late n ι β) V)
  let C := earlyAverage n L ι β (Late n ι β)
  (combinedOutput n V)ᴴ * senderAmplitude χ H p X C * combinedInput n V * addUnit ι

variable [Nonempty ι] [Nonempty β] [Nonempty σ] [Nonempty r]

omit [Nonempty β] [DecidableEq β] in
theorem earlyVector_normalized (V : Matrix (ι × β) ι ℂ) (hv : Vᴴ * V = 1) :
    ∑ a, (starRingEnd ℂ) (earlyVector n V a) * earlyVector n V a = 1 :=
  product_normalized (choi_normalized V hv)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 600000 in
theorem fixedAmplitude_bound {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ b : ℝ}
    (m : ResourceMoments χ H h μ) (hL : 0 < L) (hn : n = earlyCount (Fintype.card ι) L)
    (hb : MomentRate h μ (L : ℝ)⁻¹ b) (hs : gramCoefficient b * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2)
    (V : Matrix (ι × β) ι ℂ) (hv : Vᴴ * V = 1) :
    ‖fixedAmplitude n L χ H V - V‖ ≤ amplitudeCoefficient b * (L : ℝ)⁻¹ ^ 3 := by
  have hd := Fintype.card_pos (α := ι)
  have : NeZero n := ⟨by rw [hn, earlyCount]; positivity⟩
  have h₀ : (Fintype.card ι : ℝ) ^ 2 / n = (L : ℝ)⁻¹ := by
    rw [hn, earlyCount]
    push_cast
    field_simp
  have late := parallel_extension hv (lateVector_normalized (n := n) V hv)
  have early := attach_extension late.iso (earlyVector_normalized (n := n) V hv)
  obtain ⟨hr,he⟩ := lateSelect_error (n := n) V hv

  rw [h₀] at hr he
  have hp := lateSelect_norm (n := n) (ι := ι) (β := β)
  have hP := lateSelect_adjoint (n := n) (ι := ι) (β := β)
  have hp' := (attach_norm (L₀ := Early n ι β) _).trans hp
  have hP' : (attach (Early n ι β) (lateSelect n ι β))ᴴ =
      attach (Early n ι β) (lateSelect n ι β) := by rw [attach_adjoint, hP]
  have hc := earlyAverage_norm (β := β) (γ := Late n ι β) hL hn
  obtain ⟨ha,hR⟩ := m.early_program (γ := Late n ι β) hL hn V hv
  have ha₀ := m.amplitude_bound (live_isometry hv) late early hb hs hp hP hp' hP' hc
    (attach_left _ _) hr he ha hR
  unfold fixedAmplitude combinedInput combinedOutput
  exact (stripUnit V _).trans ha₀

end

end QuantumSwitch.Accuracy.TwoSided.Program
