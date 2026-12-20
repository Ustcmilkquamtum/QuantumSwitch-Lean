import QuantumSwitch.Stinespring.Reference.Criterion

/-! # The original unitary integral over one common Haar draw -/

open QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch

open JointReference

variable {T E R P : Register} {A : Channel T T} {q : ℕ}

theorem JointReference.haar_average [Nonempty E]
    (v : Dilation A E) (M : Channel ((T × E) × R) (T × P)) (ρ : State (T × R)) :
    plainAverage (DilationLaw.haar v) M ρ =
      ∫ U, (commonUse (v.rotate U).iso M).map ρ.matrix ∂unitaryHaarMeasure :=
  integral_map v.rotate_continuous.measurable.aemeasurable
    (plain_integrable (DilationLaw.haar v) M ρ).aestronglyMeasurable

/-- Every choice of an initial isometry on a d²-dimensional environment
gives the same criterion. This covers padded Kraus families of smaller rank. -/
theorem DilationCircuit.iff_unitary_integral [Nonempty T]
    (c : DilationCircuit T (T.tensor T) q) (ε : ℝ) :
    c.Simulates (canonical T) ε ↔
      ∀ (A : Channel T T) (v : Dilation A (T × T)) (R P : Register)
        (M : Channel ((T × (T × T)) × R) (T × P)) (ρ : State (T × R)),
        (1/2 : ℝ) * traceNorm ((c.output A R P M).map ρ.matrix -
          ∫ U, (commonUse (v.rotate U).iso M).map ρ.matrix ∂unitaryHaarMeasure) ≤ ε := by
  rw [iff_operational]
  constructor
  · intro h A v R P M ρ
    have hh := h A R P M ρ
    unfold error at hh
    have hm : canonical T A = DilationLaw.haar v :=
      DilationLaw.haar_independent (Dilation.canonical A) v
    rw [hm,JointReference.haar_average (T := T) (E := T.tensor T) (R := R) (P := P)] at hh
    exact hh
  · intro h A R P M ρ
    unfold error
    change (1/2:ℝ) * traceNorm ((c.output A R P M).map ρ.matrix -
      plainAverage (DilationLaw.haar (Dilation.canonical A)) M ρ) ≤ ε
    rw [JointReference.haar_average (T := T) (E := T.tensor T) (R := R) (P := P)]
    exact h A (Dilation.canonical A) R P M ρ

end QuantumSwitch
