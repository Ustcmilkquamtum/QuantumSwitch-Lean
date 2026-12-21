import Accuracy.Optimal.Program.Count

/-! # Integrate the prefix estimate over the common Haar frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R n : ℕ} [NeZero k] {ρ : ℝ} {F : CMatrix (Data k)}
variable {J : Type} [Fintype J]
  (D : J → Bank k 0) (f : (z : J) → CMatrix (Data k) → (D z).bundle R → ℂ)

/-- This prefix may have zero-probability outcomes. Its polynomial
field includes all auxiliary output labels among the indices z. -/
def Generated (ρ : ℝ) (n : ℕ) :=
  (∀ z x, Algebraic (fun U => f z U x)) ∧
  ∀ U, Reach k R ρ U n (evaluate D f U)

theorem averaged_tilt (hr : k ≤ R) (hp : 0 < ρ) (hl : ρ ≤ 1) (h : Generated D f ρ n) :
    Tilt R (rate ρ) (1/4) (used D n R) (X := fun z => (D z).bundle R) f := by
  intro g w hw
  let T := groupShift g w (rate ρ)
  let c (z : J) := groupPenalty R (1/4) (used D n R z g) w
  have hi (z : J) : Integrable (fun U : Basis k =>
      c z * weight (f z (U.val*T))) unitaryHaarMeasure := by
    apply Integrable.const_mul
    obtain ⟨L,a,M,he⟩ := Moments.realize (f z) (h.1 z)
    simp_rw [he,sample_mul]
    exact integrable_finsetSum _ fun i _ =>
      ((onFrame_regular a (L.action T * M) i).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have he (U : Basis k) :
      ∑ z, c z * weight (f z (U.val*T)) ≤ Real.exp (2*(1/4)*R) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
      (pointwise D f hr hw g hp hl U h.2)
    intro z _
    by_cases hh : (D z).charge R 0 n
    · simp [c,used,hh,T]
    exact (mul_eq_zero_of_right _ (invalid D f (h.2 _) z hh)).trans
      (mul_eq_zero_of_right _ (invalid D f (h.2 _) z hh)).symm
  change (∑ z, c z * (∫ U : Basis k, weight (f z (U.val*T)) ∂unitaryHaarMeasure)) ≤ _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun z _ => hi z)]
  exact (integral_mono (integrable_finsetSum _ fun z _ => hi z)
    (integrable_const _) he).trans_eq (by simp)

end QuantumSwitch.Accuracy.Optimal.Program
