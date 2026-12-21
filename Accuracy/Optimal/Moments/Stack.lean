import Accuracy.Optimal.Moments.Amplify
import Accuracy.Optimal.Moments.Magnitude

/-! # Transposed generator arrays as sums of swaps -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem joined_bound {R S : Type} [Fintype R] [Fintype S] {A B : Matrix S R ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Bound (a^2) A) (g : Bound (b^2) B) :
    Bound ((a+b)^2) (A+B) := by
  intro v
  rw [Matrix.add_mulVec,← mag_sq v,← mul_pow]
  apply mag_square_le
  rw [add_mul]
  exact (mag_add _ _).trans (add_le_add (mag_bound _ ha h) (mag_bound _ hb g))

def stack (J : Fin k → Fin k → CMatrix X) : CMatrix (more k X) :=
  Matrix.of fun i j => J j.1 i.1 i.2 j.2

def extendGen (J : Fin k → Fin k → CMatrix X) (i j : Fin k) : CMatrix (twice k X) :=
  Matrix.single i j (1:ℂ) ⊗ₖ (1 : CMatrix (more k X)) +
    (1 : CMatrix (Fin k)) ⊗ₖ ((1 : CMatrix (Fin k)) ⊗ₖ J i j)

def swapMatrix (k : ℕ) (X : Register) : CMatrix (twice k X) :=
  (1 : CMatrix (twice k X)).submatrix (swapIndex X) id

theorem swap_bound (k : ℕ) (X : Register) : Bound 1 (swapMatrix k X) := by
  have h : Bound 1 (1 : CMatrix (twice k X)) := by intro v; simp
  exact h.permute (Equiv.refl _) (swapIndex X)

theorem stack_next (J : Fin k → Fin k → CMatrix X) :
    stack (extendGen J) = swapMatrix k (more k X) +
      ((1 : CMatrix (Fin k)) ⊗ₖ ((1 : CMatrix (Fin k)) ⊗ₖ stack J)).submatrix
        (rotateIndex k X) (rotateIndex k X) := by
  ext ⟨i,a,b,x⟩ ⟨j,d,e,y⟩
  simp [stack,extendGen,swapMatrix,swapIndex,rotateIndex,Matrix.single_apply,Matrix.one_apply,
    ite_mul,ite_and]
  split_ifs <;> first | rfl | grind

theorem stack_bound {J : Fin k → Fin k → CMatrix X} (h : Bound ((n:ℝ)^2) (stack J)) :
    Bound (((n+1:ℕ):ℝ)^2) (stack (extendGen J)) := by
  rw [stack_next,Nat.cast_add,Nat.cast_one,add_comm (n:ℝ)]
  refine joined_bound zero_le_one (by positivity) (by simpa using swap_bound k (more k X)) ?_
  exact (h.tensor_left (Z := Fin k)).tensor_left.permute (rotateIndex k X) (rotateIndex k X)

end QuantumSwitch.Accuracy.Optimal.Moments
