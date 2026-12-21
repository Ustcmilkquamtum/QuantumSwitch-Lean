import Accuracy.Optimal.Moments.Targets

/-! # Changing the sign on one group outside a specified set -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

namespace Parity
variable {k n q : ℕ} {X Y : Register} {A r : ℝ} {c e : Bit}
  (I : Finset (Fin q)) (s : Fin q)

def sign (b : Bit) : ℂ := if s ∈ I ∨ b ≠ 0 then 1 else -1
def phase : Release k → ℂ
  | none => 1
  | some (b,_,_) => sign I s b

theorem sign_unit (b : Bit) : star (sign I s b) * sign I s b = 1 := by
  unfold sign; split <;> simp

theorem phase_unit (u : Release k) : star (phase I s u) * phase I s u = 1 := by
  cases u with
  | none => simp [phase]
  | some a => exact sign_unit I s a.1

theorem phase_norm (u : Release k) : ‖phase I s u‖ = 1 := by
  cases u with
  | none => simp [phase]
  | some x => simp only [phase,sign]; split <;> simp

theorem opposite (h : c ≠ e) : star (sign I s c) * sign I s e =
    if s ∈ I then 1 else -1 := by
  fin_cases c <;> fin_cases e <;> by_cases hs : s ∈ I <;> simp_all [sign]

def paint {T U : Type} (M : Matrix (Release k × T) U ℂ) :
    Matrix (Release k × T) U ℂ := Matrix.of fun y x => phase I s y.1 * M y x

theorem paint_gram {T U : Type} [Fintype T] (M N : Matrix (Release k × T) U ℂ) :
    (paint I s M)ᴴ * paint I s N = Mᴴ*N := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,paint,Matrix.of_apply,star_mul']
  exact Finset.sum_congr rfl fun u _ => by
    rw [mul_mul_mul_comm,phase_unit,one_mul]

theorem paint_bound {T U : Type} [Fintype T] [Fintype U]
    {M : Matrix (Release k × T) U ℂ} (h : Bound A M) : Bound A (paint I s M) := by
  intro v
  refine le_trans (le_of_eq ?_) (h v)
  unfold weight
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mulVec,dotProduct,paint,Matrix.of_apply,mul_assoc,← Finset.mul_sum,
    norm_mul,phase_norm,one_mul]


end Parity

end QuantumSwitch.Accuracy.Optimal.Moments
