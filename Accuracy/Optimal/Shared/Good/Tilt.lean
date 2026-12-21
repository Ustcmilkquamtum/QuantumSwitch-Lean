import Accuracy.Optimal.Shared.Good.Turn

/-! # A single direction on every shrinking helper pool -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {K R : ℕ}

def allPools (K : ℕ) (v : Fin k → ℂ) (hv : weight v = 1) : Tilt k K where
  use := shrinks
  active _ h := h
  w _ := v
  unit _ := hv.le

def measureCell (b : Bit) (v : Fin k → ℂ) : CMatrix (Record k) :=
  Precision.groups fun _ => factorOn b (ray v)

def test (b : Bit) (v : Fin k → ℂ) (η : ℝ) : CMatrix (Release k) :=
  1 + η • coord b (ray v)

theorem test_none (b : Bit) (v : Fin k → ℂ) (η : ℝ) : test b v η none none = 1 := by
  simp [test,coord,Precision.expose]

theorem coord_pos (b : Bit) {v : Fin k → ℂ} (hv : weight v = 1) :
    0 ≤ coord b (ray v) := by
  rw [← factor_coord,← uniform_select v hv,Axes.select_eq]
  exact ((Matrix.posSemidef_self_mul_conjTranspose _).submatrix _).nonneg

theorem test_one (b : Bit) {v : Fin k → ℂ} (hv : weight v = 1) {η : ℝ} (ha : 0 ≤ η) :
    1 ≤ test b v η := le_add_of_nonneg_right (smul_nonneg ha (coord_pos b hv))

theorem cell_pos (b : Bit) {v : Fin k → ℂ} (hv : weight v = 1) :
    0 ≤ measureCell b v :=
  ((coord_pos b hv).posSemidef.submatrix some).nonneg

theorem cell_drop (b : Bit) (v : Fin k → ℂ) (η : ℝ) :
    Precision.groups (fun _ => factorOn b (damp v η)) = 1 - η • measureCell b v := by
  rw [← groups_id]
  ext ⟨c,x⟩ ⟨e,y⟩
  by_cases hc : c = e
  · subst e
    simp only [Precision.groups,measureCell,Matrix.of_apply,ite_true,Matrix.sub_apply,
      Matrix.smul_apply,factorOn,damp]
    rw [← Matrix.one_kronecker_one]
    by_cases h : b = 0 <;> simp [h,sub_mul,mul_sub,mul_assoc,mul_left_comm]
  simp [Precision.groups,measureCell,hc]

theorem choose_drop (b : Bit) (v : Fin k → ℂ) (η : ℝ) (A : CMatrix (Record k)) :
    ∑ c, Iso.back (choosePair c b A) ((1 : CMatrix (Fin k)) ⊗ₖ damp v η) =
      Iso.back (keepRaw A) (1 - η • measureCell b v) := by
  simp only [choose_back]
  rw [← Iso.back_sum,sum_diagonal_moves,cell_drop]

theorem shutter_test (b : Bit) (v : Fin k → ℂ) (η : ℝ) (chosen : Bool) :
    Iso.back (shutter k chosen)
      (test b v η ⊗ₖ (1 : CMatrix (Raw k))) =
      if chosen then 1 + η • measureCell b v else 1 := by
  cases chosen
  · simp [shutter_hidden,test_none]
  rw [shutter_kept]
  ext x y
  simp [test,coord,Precision.expose,measureCell,factorOn,Matrix.one_apply]

theorem matching (M : Register) (A : CMatrix (Record k)) (chosen : Bool)
    (b : Bit) {v : Fin k → ℂ} (hv : weight v = 1)
    {η : ℝ} (ha : 0 ≤ η) {V : CMatrix M} (hV : 0 ≤ V) :
    testEffect A chosen (test b v η) V +
      (Iso.back (keepRaw A) (1 - η • measureCell b v) ⊗ₖ V) ≤
      mass A V + mass A V := by
  rw [testEffect,shutter_test,mass,← Matrix.add_kronecker,← Matrix.add_kronecker,
    ← Iso.back_add,← Iso.back_identity,← Iso.back_add]
  apply Iso.right_mono _ hV
  apply Iso.back_mono
  cases chosen
  · simp only [Bool.false_eq_true,ite_false]
    exact add_le_add le_rfl (sub_le_self _ (smul_nonneg ha (cell_pos b hv)))
  rw [ite_eq_left (show true = true from rfl)]
  exact le_of_eq (by abel)

end QuantumSwitch.Accuracy.Optimal.Shared.Good
