import Accuracy.Lower.Cross
import Accuracy.Lower.Response
import Paper.Exact.Mixture
import Paper.Exact.ChoiTest

/-!
# The two physical probes at complete dephasing

One probe changes only the relative phase of the two private records.
On each real diameter it is a convex combination of diagonal unitaries.
The second probe keeps the orthogonal records but tilts the two visible
vectors. We keep its normalization factor outside all amplitudes.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open Matrix QIT QuantumSwitch.Circuit
open scoped ComplexConjugate

def tilt (z : ℂ) : LocalFamily := fun r => Matrix.of fun i j =>
  if j = r then (if i = r then 1 else z) else 0

def plain := tilt 0
def dephase : LocalMap := MatrixMap.ofKraus plain
def up : LocalMap := cross (mark false plain) plain
def down : LocalMap := cross (mark true plain) plain

theorem plain_eq (r : Bit) : plain r = Matrix.single r r 1 := by
  ext i j
  simp [plain, tilt, single_apply]
  split_ifs <;> grind

def edge (b : Bool) (t : ℝ) : LocalMap := dephase + (t : ℂ) • direction up down b

theorem dephase_apply (X : Op) (i j : Bit) :
    dephase X i j = if i = j then X i j else 0 := by
  change cross plain plain X i j = _
  rw [cross_apply]
  fin_cases i <;> fin_cases j <;> simp [plain, tilt, mul_apply]

theorem up_apply (X : Op) (i j : Bit) :
    up X i j = if i = 1 ∧ j = 0 then X 1 0 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [up, cross_apply, mark, plain, tilt, mul_apply]

theorem down_apply (X : Op) (i j : Bit) :
    down X i j = if i = 0 ∧ j = 1 then X 0 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [down, cross_apply, mark, plain, tilt, mul_apply, Fin.sum_univ_two]

theorem edge_coherence (b : Bool) (t : ℝ) :
    edge b t (Matrix.single 1 0 1) = ((t : ℂ) * phase b) • Matrix.single 1 0 1 := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [edge, direction, phase, dephase_apply, up_apply, down_apply]

private def phaseOp (z : ℂ) : Op := !![1, 0; 0, z]

private theorem phase_unitary {z : ℂ} (hz : conj z * z = 1) :
    (phaseOp z)ᴴ * phaseOp z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseOp, Matrix.mul_apply, Fin.sum_univ_two, hz]

theorem edge_physical (b : Bool) (t : ℝ) (ht : |t| ≤ 1) :
    ∃ X : Channel Bit Bit, X.map = edge b t := by
  have hz : conj (phase b) * phase b = 1 := by cases b <;> simp [phase]
  have hneg : conj (-phase b) * -phase b = 1 := by simp [hz]
  let X := Paper.Exact.unitaryChannel (phaseOp (-phase b)) (phase_unitary hneg)
  let Y := Paper.Exact.unitaryChannel (phaseOp (phase b)) (phase_unitary hz)
  have hx : X.map = ad (phaseOp (-phase b)) := rfl
  have hy : Y.map = ad (phaseOp (phase b)) := rfl
  have h : (t+1)/2 ∈ Set.Icc (0 : ℝ) 1 := by
    have := abs_le.mp ht
    constructor <;> linarith
  refine ⟨Paper.Exact.mix X Y _ h, ?_⟩
  change Paper.Exact.blend X.map Y.map ((t+1)/2 : ℝ) = _
  rw [hx, hy]
  apply LinearMap.ext; intro ρ
  ext i j
  simp only [Paper.Exact.blend, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, ad_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [edge, direction, phase, dephase_apply, up_apply, down_apply, phaseOp] <;>
    ring_nf
  simp [Complex.I_sq]

theorem switch_edge {X Y : Channel Bit Bit} {a b : Bool} {t s : ℝ}
    (hx : X.map = edge a t) (hy : Y.map = edge b s) :
    (qSwitch X Y).map (Matrix.single (0,1) (0,0) 1) (0,1) (0,0) =
      ((t : ℂ) * phase a) * ((s : ℂ) * phase b) := by
  let ρ : CMatrix CT := Matrix.single (0,1) (0,0) 1
  have hρ : controlBlock ρ 0 0 = Matrix.single 1 0 1 := by
    ext i j; simp [ρ, controlBlock, single_apply]
  change controlBlock ((qSwitch X Y).map ρ) 0 0 1 0 = _
  rw [qSwitch_block_zero, hx, hy, hρ, edge_coherence, map_smul, edge_coherence]
  simp

end QuantumSwitch.Accuracy.Lower
