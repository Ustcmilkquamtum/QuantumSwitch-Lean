import Accuracy.Optimal.Moments.Action
import Accuracy.Optimal.Shared.LayerMeasure
import Accuracy.Optimal.Moments.PanelCost

/-! # Matrix expectations under a common Gaussian law -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared Gaussian MeasureTheory Lower Lower.Frame
open scoped Kronecker ComplexOrder MatrixOrder

variable {T X Y I : Type} [Fintype T]

structure Expect (F : (T × T → ℂ) → CMatrix X) (A : CMatrix X) : Prop where
  int : intMat (standard (T × T)) F
  mean : meanMat (standard (T × T)) F = A

namespace Expect

variable {F : (T × T → ℂ) → CMatrix X} {A : CMatrix X}

theorem right [DecidableEq Y] (h : Expect F A) :
    Expect (fun x => F x ⊗ₖ (1 : CMatrix Y)) (A ⊗ₖ (1 : CMatrix Y)) := by
  constructor
  · intro i j
    exact (h.int i.1 j.1).mul_const ((1 : CMatrix Y) i.2 j.2)
  rw [← h.mean]
  ext
  simp [meanMat,integral_mul_const]

theorem left [DecidableEq Y] (h : Expect F A) :
    Expect (fun x => (1 : CMatrix Y) ⊗ₖ F x) ((1 : CMatrix Y) ⊗ₖ A) := by
  constructor
  · intro i j
    exact (h.int i.2 j.2).const_mul ((1 : CMatrix Y) i.1 j.1)
  rw [← h.mean]
  ext
  simp [meanMat,integral_const_mul]

theorem sandwich [Fintype X] (h : Expect F A) (B : Matrix X Y ℂ) :
    Expect (fun x => Bᴴ * F x * B) (Bᴴ * A * B) := by
  refine ⟨(h.int.left _).right _,?_⟩
  rw [meanMat_right (h.int.left _),meanMat_left h.int,h.mean]

theorem sum (s : Finset I) {G : I → (T × T → ℂ) → CMatrix X} {B : I → CMatrix X}
    (h : ∀ i, Expect (G i) (B i)) :
    Expect (fun x => ∑ i ∈ s, G i x) (∑ i ∈ s, B i) := by
  constructor
  · intro a b
    simp only [Matrix.sum_apply]
    exact integrable_finsetSum _ fun i _ => (h i).int a b
  ext a b
  simp only [meanMat_apply,Matrix.sum_apply]
  rw [integral_finsetSum _ fun i _ => (h i).int a b]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun M => M a b) (h i).mean

theorem add {G : (T × T → ℂ) → CMatrix X} {B : CMatrix X}
    (h : Expect F A) (g : Expect G B) : Expect (fun x => F x + G x) (A + B) := by
  constructor
  · exact fun i j => (h.int i j).add (g.int i j)
  rw [← h.mean,← g.mean]
  ext i j
  simp only [meanMat_apply,Matrix.add_apply,integral_add (h.int i j) (g.int i j)]

theorem scalar (h : Expect F A) (a : ℝ) : Expect (fun x => a • F x) (a • A) := by
  constructor
  · intro i j
    simp only [Matrix.smul_apply,Complex.real_smul]
    exact (h.int i j).const_mul _
  rw [← h.mean]
  ext
  simp [meanMat,integral_const_mul]

theorem energy [Fintype X] (h : Expect F A) (v : X → ℂ) :
    Integrable (fun x => Moments.energy (F x) v) (standard (T × T)) ∧
      (∫ x, Moments.energy (F x) v ∂standard (T × T)) = Moments.energy A v := by
  refine ⟨(h.int.form v v).re,?_⟩
  rw [← h.mean]
  exact (integral_re (h.int.form v v)).trans (congrArg Complex.re (meanMat_form h.int v v).symm)

end Expect

variable [DecidableEq T] [Fintype X] [DecidableEq X]

def center (i j : T) : ℂ := (Fintype.card T : ℂ) * delta j i

structure Law (R : WordAct T X) (F : (T × T → ℂ) → CMatrix X) : Prop where
  pos : ∀ x, (F x).PosSemidef
  total : Expect F 1
  first : ∀ i j : T,
    Expect (fun x => collectiveK x j i • F x) (center i j • (1 : CMatrix X) + R.unit i j)
  laplace : ∀ D : CMatrix T, D.PosDef →
    Expect (fun x => Real.exp (tiltScore D x) • F x) ((‖D.det‖⁻¹)^Fintype.card T • R.act D⁻¹)

end QuantumSwitch.Accuracy.Optimal.Moments
