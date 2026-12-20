import Accuracy.Lower.Frame.Measurement
import Accuracy.Lower.Frame.Fresh

/-!
# Coherences tested by four relative phases

Polarizing a pair of orthogonal inputs lets us use the cross term
with any norm-one observable. The constant four suffices both for
control alignment and for the metric derivative estimate.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {X R E F : Type} [Fintype X] [Fintype R] [DecidableEq R] [Fintype E] [Fintype F]

def plus (u v : X → ℂ) (z : ℂ) : X → ℂ := bell 2 • (u + z • v)

theorem plus_weight {u v : X → ℂ} {z : ℂ} (hu : weight u = 1) (hv : weight v = 1)
    (huv : overlap u v = 0) (hz : ‖z‖ = 1) : weight (plus u v z) = 1 := by
  have he : overlap u (z • v) = 0 := by rw [overlap_smul_right, huv, mul_zero]
  rw [plus, weight_scale, bell_norm_sq, weight_add_orthogonal he, weight_scale, hu, hv, hz]
  norm_num

variable (K : E → CMatrix X) (u v : X × R → ℂ) (M : CMatrix (X × R))

theorem test_plus (z : ℂ) :
    test K (plus u v z) (plus u v z) M =
      (2 : ℂ)⁻¹ * ((test K u u M + z * test K u v M) +
        conj z * (test K v u M + z * test K v v M)) := by
  simp only [test, plus, runVec, Matrix.mulVec_smul, Matrix.mulVec_add, overlap_smul_left,
    overlap_smul_right, overlap_add_left, overlap_add_right, conj_bell, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [show (2 : ℂ)⁻¹ = bell 2 * bell 2 by rw [bell_sq]; norm_num]
  ring

def phases (f : ℂ → ℂ) : ℂ :=
  (f 1 - f (-1)) - Complex.I * (f Complex.I - f (-Complex.I))

theorem test_phases :
    phases (fun z => test K (plus u v z) (plus u v z) M) = 2 * test K u v M := by
  simp only [phases, test_plus, map_neg, map_one, Complex.conj_I]
  linear_combination
    (- test K u v M + test K v u M) * Complex.I_sq

private theorem phases_sub {f g : ℂ → ℂ} {a : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖f z - g z‖ ≤ 2 * a) :
    ‖phases f - phases g‖ ≤ 8 * a := by
  have he : phases f - phases g = phases (fun z => f z - g z) := by
    unfold phases
    ring
  rw [he, phases]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  have h₁ := h 1 (by simp)
  have h₂ := h (-1) (by simp)
  have h₃ := h Complex.I (by simp)
  have h₄ := h (-Complex.I) (by simp)
  linarith only [h₁,h₂,h₃,h₄]

variable [DecidableEq X] {K u v M} {G : F → CMatrix X} {ε : ℝ} {Φ Ψ : Channel X X}

theorem test_cross (h : CompleteBound Φ Ψ ε) (hK : Φ.map = MatrixMap.ofKraus K)
    (hG : Ψ.map = MatrixMap.ofKraus G) (hu : weight u = 1) (hv : weight v = 1)
    (huv : overlap u v = 0) (hM : Bound 1 M) :
    ‖test K u v M - test G u v M‖ ≤ 4 * ε := by
  have he := phases_sub
    (f := fun z => test K (plus u v z) (plus u v z) M)
    (g := fun z => test G (plus u v z) (plus u v z) M)
    (a := ε) (fun z hz => test_distance h hK hG (plus_weight hu hv huv hz) hM)
  rw [test_phases, test_phases, ← mul_sub, norm_mul, Complex.norm_ofNat] at he
  linarith only [he]

theorem test_scaled (h : CompleteBound Φ Ψ ε) (hK : Φ.map = MatrixMap.ofKraus K)
    (hG : Ψ.map = MatrixMap.ofKraus G) (hu : weight u = 1) (hv : weight v = 1)
    (huv : overlap u v = 0) {B : ℝ} (hB : 0 < B) (hM : Bound (B^2) M) :
    ‖test K u v M - test G u v M‖ ≤ B * (4 * ε) := by
  have hc : Bound 1 ((B : ℂ)⁻¹ • M) := by
    have h₀ := hM.scalar (B : ℂ)⁻¹
    rw [norm_inv,Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB,
      ← mul_pow, inv_mul_cancel₀ hB.ne', one_pow] at h₀
    exact h₀
  have he := test_cross h hK hG hu hv huv hc
  have ha {I : Type} [Fintype I] (A : I → CMatrix X) :
      test A u v ((B : ℂ)⁻¹ • M) = (B : ℂ)⁻¹ * test A u v M := by
    simp only [test, Matrix.smul_mulVec, overlap_smul_right, Finset.mul_sum]
  rw [ha, ha, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hB] at he
  exact (inv_mul_le_iff₀ hB).mp he

end QuantumSwitch.Accuracy.Lower.Frame
