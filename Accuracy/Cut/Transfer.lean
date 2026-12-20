import Accuracy.Score.Energy

/-!
# Transfer between the two returned control sectors

The four arrays are the correct and wrong returns on each input.
All estimates are summed across histories. The conclusion therefore
survives keeping any subset of classical records, without renormalization.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {J : Type} [Fintype J] {R B : J → Type}
  [∀ j, Fintype (R j)] [∀ j, Fintype (B j)]

abbrev ArrayM (R B : J → Type) := ∀ j, Matrix (R j) (B j) ℂ

def energy (X : ArrayM R B) := ∑ j, mass (X j)

theorem energy_nonneg (X : ArrayM R B) : 0 ≤ energy X :=
  Finset.sum_nonneg fun _ _ => mass_nonneg _

theorem overlap_sum (X Y : ArrayM R B) :
    ∑ j, Real.sqrt (mass (X j)) * Real.sqrt (mass (Y j)) ≤
      Real.sqrt (energy X) * Real.sqrt (energy Y) :=
  Real.sum_sqrt_mul_sqrt_le _ (fun i => mass_nonneg (X i)) (fun i => mass_nonneg (Y i))

theorem energy_sub (X Y : ArrayM R B) :
    Real.sqrt (energy (X-Y)) ≤ Real.sqrt (energy X) + Real.sqrt (energy Y) := by
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (energy_nonneg X), Real.sq_sqrt (energy_nonneg Y), mul_assoc]
  refine le_trans ?_ (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (overlap_sum X Y) (by norm_num : (0:ℝ) ≤ 2)) _) _)
  rw [energy, energy, energy, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h₁ := (neg_le_abs _).trans
    ((Complex.abs_re_le_norm _).trans (mass_cross (X j) (Y j)))
  have h₂ := (neg_le_abs _).trans
    ((Complex.abs_re_le_norm _).trans (mass_cross (Y j) (X j)))
  rw [mul_comm (Real.sqrt (mass (Y j)))] at h₂
  rw [Pi.sub_apply, mass, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re]
  change (mass (X j) - _) - (_ - mass (Y j)) ≤ _
  linarith

theorem energy_correct {X Y U V : ArrayM R B} {ε : ℝ} (he : 0 ≤ ε)
    (hu : energy U ≤ ε) (hv : energy V ≤ ε)
    (hm : energy ((X-Y)-(U-V)) ≤ 4 * ε) :
    Real.sqrt (energy (X-Y)) ≤ 4 * Real.sqrt ε := by
  have h₁ := energy_sub U V
  have h₂ := energy_sub (U-V) ((U-V)-(X-Y))
  have hn (P Q : ArrayM R B) : energy (P-Q) = energy (Q-P) := by
    simp only [energy, Pi.sub_apply, mass_abs, Matrix.sub_apply, norm_sub_rev]
  rw [sub_sub_cancel, hn (U-V) (X-Y)] at h₂
  have h₃ : Real.sqrt (energy ((X-Y)-(U-V))) ≤ 2 * Real.sqrt ε := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt he]; linarith⟩
  linarith [Real.sqrt_le_sqrt hu, Real.sqrt_le_sqrt hv]

variable [∀ j, DecidableEq (R j)]

theorem reduced_change (X Y : ArrayM R B) :
    ∑ j, traceNorm (X j * (X j)ᴴ - Y j * (Y j)ᴴ) ≤
      (Real.sqrt (energy X) + Real.sqrt (energy Y)) * Real.sqrt (energy (X-Y)) := by
  refine (Finset.sum_le_sum (fun j _ => purified_sub (X j) (Y j))).trans ?_
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_le_add (overlap_sum X (X-Y)) (overlap_sum Y (X-Y))

theorem control_transfer {X Y U V : ArrayM R B} {ε : ℝ} (he : 0 ≤ ε)
    (hx : energy X ≤ 1) (hy : energy Y ≤ 1)
    (hu : energy U ≤ ε) (hv : energy V ≤ ε)
    (hm : energy ((X-Y)-(U-V)) ≤ 4 * ε) :
    ∑ j, traceNorm ((X j * (X j)ᴴ + U j * (U j)ᴴ) - (Y j * (Y j)ᴴ + V j * (V j)ᴴ))
      ≤ 8 * Real.sqrt ε + 2 * ε := by
  have ht : ∑ j, traceNorm (X j * (X j)ᴴ - Y j * (Y j)ᴴ) ≤ 8 * Real.sqrt ε := by
    refine (reduced_change X Y).trans ?_
    have h₁ : Real.sqrt (energy X) + Real.sqrt (energy Y) ≤ 2 := by
      linarith [Real.sqrt_le_sqrt hx, Real.sqrt_le_sqrt hy, Real.sqrt_one]
    exact (mul_le_mul h₁ (energy_correct he hu hv hm) (by positivity) (by norm_num)).trans
      (by linarith)
  refine le_trans ?_ (add_le_add ht (show energy U + energy V ≤ 2 * ε by linarith))
  rw [energy,energy,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [add_sub_add_comm]
  refine (traceNorm_add_le ..).trans (add_le_add le_rfl ((distance_triangle ..).trans ?_))
  rw [traceNorm_posSemidef_eq_trace_re _ (posSemidef_self_mul_conjTranspose _),
    traceNorm_posSemidef_eq_trace_re _ (posSemidef_self_mul_conjTranspose _)]
  exact le_rfl

end QuantumSwitch.Accuracy.Cut
