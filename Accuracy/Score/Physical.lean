import Accuracy.Score.Column
import Accuracy.Score.Sums

/-!
# Identification with the physical private erasure records

Each branch is a raw homogeneous success polynomial followed by an
erasure metric at each lost input. After averaging the unitary factor,
the physical reference marginal is the sum of the polynomial kernels.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT MeasureTheory Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {m q : ℕ}

def recordVector (H : Branch I m q) (K L : CMatrix I) : Matrix (I × Words m I) Unit ℂ :=
  ((1 : CMatrix I) ⊗ₖ power m L) * H * monomial q K

def recordState (H : Branch I m q) (K L : CMatrix I) : CMatrix (I × Words m I) :=
  recordVector H K L * (recordVector H K L)ᴴ

def marginal (H : Branch I m q) (K L : CMatrix I) : CMatrix I :=
  partialTraceB (recordState H K L)

def observe (H : Branch I m q) (L : CMatrix I) : MatrixMap (Pairs q I) I :=
  (MatrixMap.partialTraceB I (Words m I)).comp
    ((sandwich ((1 : CMatrix I) ⊗ₖ power m L)).comp (sandwich H))

theorem observe_eq (H : Branch I m q) (S L : CMatrix I) (U : Matrix.unitaryGroup I ℂ) :
    observe H L (particle q S U) = marginal H (U.valᵀ * S) L := by
  let P := (1 : CMatrix I) ⊗ₖ power m L
  change partialTraceB (P * (H * particle q S U * Hᴴ) * Pᴴ) = _
  simp only [marginal, recordState, recordVector, particle, conjTranspose_mul,
    Matrix.mul_assoc, P]

variable [Nonempty I]

theorem observe_mean (H : Branch I m q) (S L : CMatrix I) :
    observe H L (∫ U, particle q S U ∂unitaryHaarMeasure) =
      ∑ i, reduction (atom H i) (power m (Lᴴ*L)) (power q (Sᴴ*S)) := by
  let P := (1 : CMatrix I) ⊗ₖ power m L
  change partialTraceB (P * (H * (∫ U, particle q S U ∂unitaryHaarMeasure) * Hᴴ) * Pᴴ) = _
  rw [average_raw, slide, power_adjoint, power_mul, Matrix.sum_mul, marginal_sum]
  simp only [reduction, density, power_transpose]

theorem particle_integrable_at (S : CMatrix I) (q : ℕ) :
    Integrable (particle q S) unitaryHaarMeasure := by
  have he : particle q S = fun U => sandwich (tensorRight q Sᵀ) (haarParticle q U) :=
    funext (particle_eq q S)
  rw [he]
  exact (sandwich (tensorRight q Sᵀ)).toContinuousLinearMap.integrable_comp
    (particle_integrable (I := I) q)

theorem marginal_integrable (H : Branch I m q) (S L : CMatrix I) :
    Integrable (fun U : Matrix.unitaryGroup I ℂ => marginal H (U.valᵀ * S) L)
      unitaryHaarMeasure := by
  simp_rw [← observe_eq]
  exact (observe H L).toContinuousLinearMap.integrable_comp (particle_integrable_at S q)

theorem marginal_mean (H : Branch I m q) (S L : CMatrix I) :
    (∫ U : Matrix.unitaryGroup I ℂ, marginal H (U.valᵀ * S) L ∂unitaryHaarMeasure) =
      ∑ i, reduction (atom H i) (power m (Lᴴ*L)) (power q (Sᴴ*S)) := by
  simp_rw [← observe_eq]
  rw [← observe_mean]
  exact (observe H L).toContinuousLinearMap.integral_comp_comm (particle_integrable_at S q)

def meanResponse (H : Branch I m q) (p : ℝ) (x : Raw I) : CMatrix I :=
  ∑ i, kernel (atom H i) p x

theorem meanResponse_eq (H : Branch I m q) {p : ℝ} {x : Raw I}
    {S L : CMatrix I} (hs : Sᴴ*S = success p x) (hl : Lᴴ*L = erasure p x) :
    meanResponse H p x =
      ∫ U : Matrix.unitaryGroup I ℂ, marginal H (U.valᵀ * S) L ∂unitaryHaarMeasure := by
  rw [marginal_mean, hs, hl]
  rfl

theorem meanResponse_smooth (H : Branch I m q) (p : ℝ) :
    Smooth (fun y => center (meanResponse H p y)) :=
  centered_smooth_sum (f := fun i => kernel (atom H i) p) (s := Finset.univ)
    (fun i _ => kernel_smooth (atom H i) p)

theorem meanResponse_bound {H : Branch I m q} {p α : ℝ} {ℓ : ℕ}
    (hH : low α (Γ I m) * H = H) (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hℓ : q ≤ ℓ) {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) :
    score (fun y => center (meanResponse H p y)) x ≤
      scoreCost I α p ℓ * (meanResponse H p x).trace.re :=
  centered_score_sum (f := fun i => kernel (atom H i) p) (s := Finset.univ)
    (fun i _ => kernel_smooth (atom H i) p) (fun i _ => kernel_uniform (atom_low hH i) ha hp hq hℓ hx)

end QuantumSwitch.Accuracy.Score
