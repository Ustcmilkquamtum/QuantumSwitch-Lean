import Accuracy.Optimal.Moments.SingleBell
import Accuracy.Optimal.Moments.LocalRecord
import Accuracy.Optimal.Moments.Socket

/-! # Bell contraction on a fresh record and visible answer -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem spect_dag {X Y H : Type} [DecidableEq H] (L : Matrix Y X ℂ) :
    (spect H L)ᴴ = spect H Lᴴ := by
  rw [spect,spect,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem link_dag {X Y H : Type} (E : Fin k → Fin k → Matrix Y X ℂ) (R : Fin k → Fin k → CMatrix H) :
    (link E R)ᴴ = link (fun i j => (E j i)ᴴ) (fun i j => (R j i)ᴴ) := by
  simp only [link,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker]
  rw [Finset.sum_comm]

namespace Slot
variable (S : Slot k X Y) (u : Axes k)

abbrev WireReg := Register.of S.Wire

def dots (c e : Bit) (i j : Fin k) := S.d (c,i) (e,j)

def bell (c e : Bit) : CMatrix S.Front :=
  link (fun i j => u.unitOp (c,i) (e,j)) (S.dots c e)

theorem bell_eq (c e : Bit) :
    S.bell u c e = spect S.Wire (u.port c) * plainGrid (S.dots c e) * (spect S.Wire (u.port e))ᴴ := by
  rw [spect_dag,plainGrid,link_left,link_right,bell]
  simp_rw [u.port_unit]

theorem bell_bound (c e : Bit) : Bound ((k:ℝ)^2) (S.bell u c e) := by
  have h := plain_bound _ (show ∀ i j, Bound 1 (S.dots c e i j) from fun i j => S.d_bound _ _)
  have h₁ : Bound 1 (spect S.Wire (u.port c)) := (u.port_bound c).tensor_right
  have h₂ : Bound 1 (spect S.Wire (u.port e))ᴴ :=
    (u.port_bound e).tensor_right.adjoint zero_le_one
  rw [bell_eq]
  simpa only [mul_one,one_mul] using h₂.comp (h.comp h₁ zero_le_one)
    (by rw [one_mul]; positivity)

theorem bell_adj (c e : Bit) : (S.bell u c e)ᴴ = S.bell u e c := by
  rw [bell,link_dag]
  simp only [Axes.unitOp_adjoint,dots,d_adjoint,bell]
  rfl

theorem bell_supported (c e : Bit) : Supported (u.markProj S.Wire) (S.bell u c e) := by
  constructor
  · simp only [bell,link,Axes.markProj,Matrix.mul_sum,← Matrix.mul_kronecker_mul,
      Axes.unitOp,Axes.select_left,one_mul]
  simp only [bell,link,Axes.markProj,Matrix.sum_mul,← Matrix.mul_kronecker_mul,
    Axes.unitOp,Axes.select_right,mul_one]

theorem bell_sum (c e : Bit) :
    S.bell u c e = ∑ i, ∑ j, u.markStep S.Wire c e i j * S.visible c e i j := by
  simp only [bell,link,Axes.markStep,visible,← Matrix.mul_kronecker_mul,one_mul,mul_one,dots]

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
