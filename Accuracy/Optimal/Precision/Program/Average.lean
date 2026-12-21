import Accuracy.Optimal.Precision.Program.Derivative

/-! # Averaging the actual derivative row on the single public U coordinate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

open Moments.Layers
theorem shifted_integrable [NeZero k] (f : CMatrix (Data k) → Fin k → ℂ)
    (h : ∀ x, Algebraic (fun U => f U x)) (A : CMatrix (Data k)) :
    Integrable (fun V : Basis k => weight (f (V.val * A))) unitaryHaarMeasure := by
  obtain ⟨L,a,M,he⟩ := Moments.realize f h
  simp_rw [he,sample_mul]
  exact integrable_finsetSum _ fun i _ =>
    ((onFrame_regular a (L.action A * M) i).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

theorem shifted_mean (g : Bit) (w : Fin k → ℂ) (hw : lengthSq w = 1) :
    ∑ z : IndexAt S C a s, groupPenalty R (1/4) (raw S C a s z.2.2.2 g).D w *
      (∫ V : Basis k, weight (witness S C a F p s e z (V.val * groupShift g w (1/13)))
        ∂unitaryHaarMeasure) ≤ Real.exp (2*(1/4)*R) := by
  have hi (z : IndexAt S C a s) := (shifted_integrable (witness S C a F p s e z)
    (poly_witness S C a F p s e z) (groupShift g w (1/13))).const_mul
      (groupPenalty R (1/4) (raw S C a s z.2.2.2 g).D w)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun z _ => hi z)]
  exact (integral_mono (integrable_finsetSum _ fun z _ => hi z) (integrable_const _)
    (witness_bound S C a F p s e · g hw)).trans_eq (by simp)

def markedCost := ∑ z, weight (changedRow S C a F p s c e z)
def sourceCost := ∑ z, weight (extracted S C a s z e (actual S C a F p s))

theorem averaged (hne : c ≠ e) (x : World k K) :
    (∫ V, markedCost S C a (renew (frames x) V) p s c e ∂unitaryHaarMeasure) ≤
      (112 / (1/13) * (R:ℝ))^2 *
        ((∫ V, sourceCost S C a (renew (frames x) V) p s e ∂unitaryHaarMeasure) +
         Real.exp (-(R : ℝ))) := by
  simp only [markedCost,sourceCost,row_eq,actual_eq]
  exact program_derivative_row (witness S C a (frames x) p s e)
    (poly_witness S C a (frames x) p s e)
    (D := fun z g => (raw S C a s z.2.2.2 g).D)
    (Q := fun z g => (raw S C a s z.2.2.2 g).Q)
    (X := fun z g => cut S C a s z.2.2.2 g)
    (fun _ _ => Survivor.positive _) (fun _ _ => raw_trace S C a s _ _)
    (fun _ _ => Survivor.proj _) (fun _ _ => Survivor.other_orthogonal _)
    (fun _ _ => cut_proj S C a s _ _) (fun _ _ => raw_cut S C a s _ _)
    S.radius (τ := 1/13) (η := 1/4) (by norm_num) (by norm_num) (by norm_num)
    le_rfl hne (shifted_mean S C a (frames x) p s e)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
