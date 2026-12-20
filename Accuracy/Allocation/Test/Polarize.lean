import Accuracy.Allocation.Test.Four

/-! # Retaining exactly the cross term between the two colors -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

theorem wave_phase (C : Layout I T) (d : Color) (U : MatrixMap T T.controlled) (z : ℂ) :
    wave C d (U (phaseOp C z)) =
      bitScale • (wave C d (U (direct C 0)) + z • wave C d (U (direct C 1))) := by
  ext i _
  simp [phaseOp,wave]
  ring

theorem four_cross (C : Layout I T) (U : MatrixMap T T.controlled) :
    four (Pair I) (fun z => cross C (U (phaseOp C z))) =
      wave C 1 (U (direct C 1)) * (wave C 0 (U (direct C 0)))ᴴ := by
  refine Eq.trans ?_ (four_interference (wave C 1 (U (direct C 0))) (wave C 1 (U (direct C 1)))
    (wave C 0 (U (direct C 0))) (wave C 0 (U (direct C 1))))
  apply congrArg (four (Pair I))
  funext z
  rw [cross,wave_phase C 1 U z,wave_phase C 0 U z]
  rfl

def directVec (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (j : H.J) :
    Matrix (Pair I) (H.P I j) ℂ :=
  Matrix.of fun y w => wave C d (Q j w (direct C d)) y ()

def flagVec (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (j : H.J) :
    Matrix (Pair I) (H.P I j) ℂ :=
  Matrix.of fun y w => g C Q d j (y,w) ()

def withDirect (C : Layout I T) (Q : SlotsMap I T H) :=
  ∑ j, directVec C Q 1 j * (directVec C Q 0 j)ᴴ

def withFlag (C : Layout I T) (Q : SlotsMap I T H) :=
  ∑ j, flagVec C Q 1 j * (flagVec C Q 0 j)ᴴ

def withIdeal (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) :=
  ∑ x, wave C 1 (switchOp (Physical.kraus C p Z x) (direct C 1)) *
      (wave C 0 (switchOp (Physical.kraus C p Z x) (direct C 0)))ᴴ

theorem four_physical (C : Layout I T) (Q : SlotsMap I T H) :
    four (Pair I) (fun z => physicalTerm C Q (phaseOp C z)) = withDirect C Q := by
  unfold physicalTerm withDirect
  rw [four_sum (fun j z => ∑ w, cross C (Q j w (phaseOp C z)))]
  refine sum_congr rfl fun j _ => ?_
  rw [four_sum (fun w z => cross C (Q j w (phaseOp C z)))]
  simp only [four_cross]
  ext
  simp [directVec,Matrix.sum_apply,Matrix.mul_apply]

theorem four_ideal (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) :
    four (Pair I) (fun z => idealTerm C p Z (phaseOp C z)) = withIdeal C p Z := by
  unfold idealTerm withIdeal
  rw [four_sum (fun x z => cross C (switchOp (Physical.kraus C p Z x) (phaseOp C z)))]
  exact sum_congr rfl fun x _ => four_cross C (switchOpRight (Physical.kraus C p Z x))

theorem retained_response [Nonempty I] (hs : c.Simulates ε) (hQ : Realizes c A Q)
    (hpos : PositiveSelection c A hN) (hε : 0 < ε) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) :
    traceNorm (withDirect C Q - withIdeal C p Z) ≤ 56 * (N:ℝ)^2 * ε := by
  let X := fun z => physicalTerm C Q (phaseOp C z)
  let Y := fun z => idealTerm C p Z (phaseOp C z)
  have he : traceNorm (four (Pair I) (X-Y)) ≤ 2 * (28 * (N:ℝ)^2 * ε) :=
    four_bound (fun z hz => isolate hs hQ hpos hε C hA (phase_norm C z hz))
  rw [map_sub,show four (Pair I) X = _ from four_physical C Q,
    show four (Pair I) Y = _ from four_ideal C p Z] at he
  linarith

end QuantumSwitch.Accuracy.Allocation.Test
