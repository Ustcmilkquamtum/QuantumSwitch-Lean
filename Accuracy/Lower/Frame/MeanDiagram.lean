import Accuracy.Lower.Frame.VisibleError
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Averaging the diagram coefficients over the frames

Only the raw array depends on the two independent frames. Integrating
this finite array first gives a single diagram that controls the
mixed response and all visible tests simultaneously, for every pair
of private metrics.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {C : Protocol k n} {J : Type} [Fintype J]

namespace Diagram

def measured (d : Diagram k J) (Z W D : CMatrix (Pair k)) : Array2 k J →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, D i j • d.read Z W i j

theorem measured_apply (d : Diagram k J) (Z W D : CMatrix (Pair k)) (a : Array2 k J) :
    d.measured Z W D a = against D (fun i j => d.read Z W i j a) := by
  simp only [against,measured,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

end Diagram

variable [NeZero k]

namespace Location

def frameArray (C : Protocol k n) (A B : Location k n) (p : Basis k × Basis k) :=
  rawData C (A.frame p.1) (B.frame p.2)

def meanArray (C : Protocol k n) (A B : Location k n) :=
  ∫ p, frameArray C A B p ∂frames k

theorem rawData_eq (C : Protocol k n) (A B : Location k n) (a : RawIndex C) (i j : Pair k) :
    rawData C A B a i j =
      conj (reduced C B.raw A.raw 0 0 (i.1,a.1.1,a.1.2,slot j.1)) *
        reduced C B.raw A.raw 0 1 (i.2,a.2,a.1.2,slot j.2) := by
  rw [reduced_packed,reduced_packed,
    packed_slot _ a.1 (i.1,j.1), packed_slot _ (a.2,a.1.2) (i.2,j.2)]
  rfl

theorem frameArray_continuous (C : Protocol k n) (A B : Location k n) :
    Continuous (frameArray C A B) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [frameArray,rawData_eq]
  have hf (c : Bit) := continuous_reduced_joint (J := Basis k × Basis k)
    C B.raw A.raw continuous_snd continuous_fst 0 c
  exact ((continuous_apply (i.1,a.1.1,a.1.2,slot j.1)).comp (hf 0)).star.mul
    ((continuous_apply (i.2,a.2,a.1.2,slot j.2)).comp (hf 1))

theorem frameArray_integrable (C : Protocol k n) (A B : Location k n) :
    Integrable (frameArray C A B) (frames k) :=
  (frameArray_continuous C A B).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mean_linear (C : Protocol k n) (A B : Location k n) (L : Array2 k (RawIndex C) →ₗ[ℂ] ℂ) :
    L (meanArray C A B) = ∫ p, L (frameArray C A B p) ∂frames k :=
  (L.toContinuousLinearMap.integral_comp_comm (frameArray_integrable C A B)).symm

variable {A B : Location k n}

theorem mean_response (C : Protocol k n) (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) (I : Finset (Pair k)) (P D : CMatrix (Pair k)) :
    (diagram C A B).response I A.G.Z B.G.Z P D (meanArray C A B) =
      average C A B I P D := by
  rw [mean_linear,average]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p =>
    (mixed_diagram (B := B.frame p.2) (A := A.frame p.1) C hd hu I P D).symm

theorem measured_physical (C : Protocol k n) (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) (D : CMatrix (Pair k)) :
    (diagram C A B).measured A.G.Z B.G.Z D (rawData C A B) =
      against D (rho (physicalKraus C (B.family A)) B.V) := by
  rw [Diagram.measured_apply]
  exact congrArg (against D) (funext fun i => funext fun j => (rho_physical C hd hu i j).symm)

omit [NeZero k] in
theorem measured_ideal (A B : Location k n) (D : CMatrix (Pair k)) :
    (chainDiagram k).measured A.G.Z B.G.Z D (chainArray k) =
      against D (rho (ideal A B) B.V) := by
  rw [Diagram.measured_apply]
  exact congrArg (against D) (funext fun i => funext fun j => (rho_ideal A B i j).symm)

set_option maxHeartbeats 600000 in
theorem mean_error {ε R : ℝ} {D : CMatrix (Pair k)} (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) (hR : 0 < R) (hD : Bound (R^2) (reshuffle D))
    (he : ∀ U V, SimulatesPair C (A.frame U) (B.frame V) ε) :
    ‖(diagram C A B).measured A.G.Z B.G.Z D (meanArray C A B) -
      (chainDiagram k).measured A.G.Z B.G.Z D (chainArray k)‖ ≤ R * (4 * ε) := by
  let L := (diagram C A B).measured A.G.Z B.G.Z D
  let z := (chainDiagram k).measured A.G.Z B.G.Z D (chainArray k)
  have hi : Integrable (fun p => L (frameArray C A B p)) (frames k) :=
    L.toContinuousLinearMap.integrable_comp (frameArray_integrable C A B)
  have hz : (∫ _ : Basis k × Basis k, z ∂frames k) = z := by simp
  change ‖L (meanArray C A B) - z‖ ≤ _
  rw [mean_linear, ← hz, ← integral_sub hi (integrable_const z)]
  apply probability_bound
  intro p
  have h := (he p.1 p.2).against_error hR hD
  rw [← measured_physical (A := A.frame p.1) (B := B.frame p.2) C hd hu,
    ← measured_ideal] at h
  exact h

end Location
end QuantumSwitch.Accuracy.Lower.Frame
