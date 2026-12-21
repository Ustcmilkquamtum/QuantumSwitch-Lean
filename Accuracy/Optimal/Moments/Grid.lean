import Accuracy.Optimal.Moments.Law
import Accuracy.Optimal.Moments.Compression
import Accuracy.Score.MatrixBounds

/-! # A square matrix with entries in the infinitesimal action -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame Shared Gaussian MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {k : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {F : Sample k → CMatrix X}

def turn {I : Type} (r : Bool) (i j : I) := if r then j else i

def border (k : ℕ) (a b : Bit) : ℂ := if a = b then 2*(k:ℂ) else 0

def WordAct.grid (R : WordAct (Data k) X) (a b : Bit) (r : Bool) :
    CMatrix (Fin k × X) := Matrix.of fun i j =>
  R.unit (a,turn r i.1 j.1) (b,turn r j.1 i.1) i.2 j.2

def outcome (a b : Bit) (r : Bool) (x : Sample k) : CMatrix (Fin k) :=
  if r then portion (collectiveK x) b a else (portion (collectiveK x) b a)ᵀ

theorem outcome_entry (a b : Bit) (r : Bool) (x : Sample k) (i j : Fin k) :
    outcome a b r x i j = collectiveK x (b,turn r j i) (a,turn r i j) := by
  cases r <;> simp [outcome,turn,portion_entry]

theorem trans_le {I : Type} [Fintype I] [DecidableEq I] (B : CMatrix I) : ‖Bᵀ‖ ≤ ‖B‖ := by
  by_cases h : B = 0
  · simp [h]
  exact Score.opNorm_transpose_le (norm_pos_iff.mpr h) le_rfl

theorem outcome_norm (a b : Bit) (r : Bool) (x : Sample k) :
    ‖outcome a b r x‖ ≤ ‖portion (collectiveK x) b a‖ := by
  unfold outcome
  split
  · exact le_rfl
  exact trans_le _

theorem center_border (a b : Bit) (r : Bool) (i j : Fin k) :
    center (a,turn r i j) (b,turn r j i) = border k a b * (1 : CMatrix (Fin k)) i j := by
  by_cases h : a = b
  · subst b
    cases r <;> simp [turn,center,delta,Bit,border,Matrix.one_apply,eq_comm]
  simp [center,delta,border,Ne.symm h,h]

variable {R : WordAct (Data k) X}

theorem Law.grid (h : Law R F) (a b : Bit) (r : Bool) :
    Expect (fun x => outcome a b r x ⊗ₖ F x)
      (border k a b • (1 : CMatrix (Fin k × X)) + R.grid a b r) := by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩
    simp only [Matrix.kroneckerMap_apply,outcome_entry]
    exact (h.first (a,turn r i j) (b,turn r j i)).int u v
  ext ⟨i,u⟩ ⟨j,v⟩
  have he := congrArg (fun M => M u v) (h.first (a,turn r i j) (b,turn r j i)).mean
  rw [← Matrix.one_kronecker_one (m := Fin k) (n := X)]
  simpa only [meanMat_apply,Matrix.kroneckerMap_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,WordAct.grid,Matrix.of_apply,outcome_entry,
    center_border,mul_assoc] using he

theorem border_norm (k : ℕ) (c e : Bit) : ‖border k c e‖ ≤ 2*(k:ℝ) := by
  unfold border
  split <;> simp

end QuantumSwitch.Accuracy.Optimal.Moments
