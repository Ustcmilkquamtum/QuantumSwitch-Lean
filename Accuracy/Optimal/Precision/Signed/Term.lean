import Accuracy.Optimal.Precision.Signed.Expense
import Accuracy.Optimal.Moments.SignState
import Accuracy.Optimal.Shared.Signed.Probe
import Accuracy.Optimal.Moments.RecordWeight

/-! # The inverse probe is the joint test plus an off-diagonal term -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable (u v : Axes k) {c d : Bit} (h : c ≠ d) {t : ℝ}

theorem invariant (I : Finset (Fin q)) (s : Fin q) (γ : ℝ) :
    Parity.rotate I s (test u v γ) = test u v γ := by
  ext p z
  by_cases hp : p = z
  · subst z
    rw [Parity.rotate,Matrix.of_apply,mul_right_comm,Parity.phase_unit,one_mul]
  rw [Parity.rotate,Matrix.of_apply]
  simp only [test,Matrix.add_apply,Matrix.one_apply_ne hp,zero_add]
  cases p with
  | none => simp [expose]
  | some a =>
    cases z with
    | none => simp [expose]
    | some b =>
      rcases a with ⟨i,a⟩
      rcases b with ⟨j,b⟩
      by_cases hij : i = j
      · subst j
        rw [mul_right_comm]
        simp only [Parity.phase,Parity.sign_unit,one_mul]
      simp [expose,pairTest,groups,hij]

theorem place_pair (W : CMatrix (Data k)) (a b : Bit) (x y i j : Fin k) :
    u.place W (some (a,x,i)) (some (b,y,j)) =
      u.dir a x * W (a,i) (b,j) * star (u.dir b y) := by
  simp [Axes.place,Matrix.mul_apply,apply_ite star,mul_ite,ite_mul]

include h in
theorem joint :
    u.place (v.line c c + v.line d d) = expose (pairTest u v) := by
  ext p z
  rcases p with _|⟨a,x,i⟩
  · simp [Axes.place,Matrix.mul_apply,expose]
  rcases z with _|⟨b,y,j⟩
  · simp [Axes.place,Matrix.mul_apply,expose]
  rw [place_pair]
  have two (a : Bit) : a = c ∨ a = d := by
    fin_cases c <;> fin_cases d <;> fin_cases a <;> simp_all
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
    simp [expose,pairTest,groups,Axes.line_entry,h,h.symm,ray,vecMulVec] <;> ring

def gain (t : ℝ) := t^2/(1-t^2)
def cross (v : Axes k) (c d : Bit) (t : ℝ) := (t/(1-t^2)) • (v.line c d + v.line d c)

include h in
theorem cross_zero (i j : Data k) (hij : i.1 = j.1) :
    cross v c d t i j = 0 := by
  simp [cross,Axes.line_entry]
  split_ifs <;> simp_all

include h in
theorem probe_inv (ht : t^2 < 1) :
    u.represent (Signed.probe v c d t)⁻¹ = test u v (gain t) + u.place (cross v c d t) := by
  rw [Signed.probe_eq,tiltLink_inverse h (v.unit c) (v.unit d) ht,Axes.represent_add,
    Axes.represent_add,Axes.represent_one,Axes.place_smul _ _ (t^2/(1-t^2)),
    ← line_off_eq v c c,← line_off_eq v d d,joint u v h,test,gain,cross,
    ← Axes.line_adj v c d,line_off_eq v c d]
  abel


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
