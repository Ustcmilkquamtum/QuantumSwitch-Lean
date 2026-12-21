import Accuracy.Optimal.Shared.Diagonal.Rare

/-! # Tests supported on the B list and reference -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript World PhysicalPlan
variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (F : Frames k K) (c e : Bit) (p : Trial K) (s : Fin q) (x y : Fin k)
  {P Q V W : CMatrix (Tape k q)} {H : ℝ}

def far (M : CMatrix (S.Evidence C a)) :=
  ∀ T : CMatrix (Tape k q), S.takeTape C a true T * M = M * S.takeTape C a true T

theorem far_B (T : CMatrix (Tape k q)) (Z : CMatrix (Fin k)) :
    far S C a (S.board C a false T Z) := by
  intro M
  rw [Setting.board_tape,Setting.boardA,Setting.boardB]
  simp only [attach,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,split_commute]

theorem far_J {M : CMatrix (S.Evidence C a)} (h : far S C a M) :
    M * J S C a c s x = J S C a c s x * M := by
  rw [J,Setting.piece,Setting.tile,← Setting.board_tape]
  exact (h _).symm

def Probe (f : (Fin k → S.Evidence C a → ℂ) → ℝ) :=
  ∃ G : Type, ∃ _ : Fintype G, ∃ M : G → Fin k → CMatrix (S.Evidence C a),
    (∀ j y, far S C a (M j y)) ∧
    ∀ v, f v = ∑ j, weight (∑ y, M j y *ᵥ v y)

theorem probe_X : Probe S C a (testLine (S.Bline C a 0 s)) := by
  refine ⟨Bit,inferInstance,fun j y => S.grpLine C a false s j 0 0 y,
    fun _ _ => far_B S C a _ _,fun v => ?_⟩
  simp only [Setting.panel_B,Setting.panel_value,Setting.grpLine_value]

def asRef (s : Fin q) (v : Fin k → S.Evidence C a → ℂ) :=
  ∑ y, testReal (S.refB C a s) (v y)

theorem probe_ref : Probe S C a (asRef S C a s) := by
  let N (j : Bit) (z : Fin k) :=
    S.piece C a false s j j 1 (columnUnit (0,z)) (columnUnit (0,z))
  let M (p : Fin k × Bit) (y : Fin k) : CMatrix (S.Evidence C a) :=
    if p.1 = y then ∑ z, N p.2 z else 0
  refine ⟨Fin k × Bit,inferInstance,M,?_,?_⟩
  · intro i y T
    unfold M
    split
    · rw [Matrix.mul_sum,Matrix.sum_mul]
      exact Finset.sum_congr rfl fun z _ => far_B S C a _ _ T
    · rw [Matrix.mul_zero,Matrix.zero_mul]
  intro v
  rw [asRef,Setting.rPanel_B,Setting.rPanel_groups,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [testReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (∑ y, M (i,j) y *ᵥ v y) = (∑ z, N j z) *ᵥ v i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [M]
    · intro z _ hz
      simp [M,Ne.symm hz]
  have h := testReal_gram (N j) (v i)
  simp only [N,Setting.grpRef_cross] at h
  rw [he,Matrix.sum_mulVec,h]

end QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
