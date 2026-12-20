import Accuracy.Lower.Frame.Close

/-!
# Zero contraction for all directed local tests

Represent a transfer between the two decoded colours as a matrix
between their raw coordinates. The spectator corners give the same
zero contraction as a single mark. The adjoint exchanges the two
directions.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Kronecker

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]

theorem inner_adjoint {T : Register} {E : Type} [Fintype E]
    (A : E → CMatrix T) (M : CMatrix E) :
    innerStep A (changeRecord Mᴴ A) = (innerStep A (changeRecord M A))ᴴ := by
  simp only [innerStep, changeRecord, Matrix.mul_sum, Matrix.mul_smul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]

namespace Geometry

def directed (G : Geometry k) (c d : Bit) (M : Matrix (S × Pair k) (R × Pair k) ℂ) :
    Matrix (S × Private k) (R × Private k) ℂ :=
  ((1 : CMatrix S) ⊗ₖ (G.decode c)ᴴ) *
    (M * ((1 : CMatrix R) ⊗ₖ G.decode d))

theorem directed_corner (G : Geometry k) (c d : Bit) (M : Matrix (S × Pair k) (R × Pair k) ℂ)
    (s : S) (r : R) :
    corner (G.directed c d M) s r = (G.decode c)ᴴ * (corner M s r * G.decode d) := by
  ext i j
  simp [corner, directed, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

theorem directed_adjoint (G : Geometry k) (c d : Bit) (M : Matrix (S × Pair k) (R × Pair k) ℂ) :
    (G.directed c d M)ᴴ = G.directed d c Mᴴ := by
  simp only [directed, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem directed_mark (G : Geometry k) (D : CMatrix (Pair k)) :
    (G.decode 0)ᴴ * (D * G.decode 1) = G.mark D := by
  ext u v
  cases u <;> cases v <;>
    simp only [mark, Matrix.of_apply, transfer, Matrix.mul_assoc] <;>
    simp [shift, decode, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

theorem directed_zero (G : Geometry k) (V : Basis k) (c d : Bit) (hne : c ≠ d)
    (M : Matrix (S × Pair k) (R × Pair k) ℂ) (a : S) (r : R) :
    innerStep (T := Wire k) (G.kraus V) (changeRecord (corner (G.directed c d M) a r)
      (G.kraus V)) = 0 := by
  have hz (D : CMatrix (Pair k)) :
      innerStep (T := Wire k) (G.kraus V) (changeRecord (G.mark D) (G.kraus V)) = 0 := by
    have he : changeRecord (T := Wire k) (G.mark D) (G.kraus V) =
        alter (G.mark D) (G.kraus V) := by
      funext i
      ext x y
      simp [changeRecord, alter, Matrix.sum_apply, Matrix.mulVec, dotProduct]
    rw [he]
    exact G.mark_zero V D
  rw [directed_corner]
  rcases (show c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0 by
    revert hne
    exact (by decide : ∀ c d : Bit, c ≠ d → c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0) c d)
    with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [G.directed_mark, hz]
  · have he := congrArg Matrix.conjTranspose (G.directed_mark (corner M a r)ᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at he
    rw [he, inner_adjoint, hz, Matrix.conjTranspose_zero]

variable {X Y : Register} {n : ℕ} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {t : Fin n} {v : Space C (Private k) R → ℂ}

theorem directed_last (G : Geometry k) (V : Basis k) (c d : Bit) (hne : c ≠ d)
    (ht : b.family t = G.kraus V) (M : Matrix (S × Pair k) (R × Pair k) ℂ)
    (hv : v ∈ sector C R (b.before t.val)) :
    touch C t (G.directed c d M) v ∈ sector C S (b.last t) := by
  refine Base.touch_new _ hv ?_
  intro a r
  rw [ht]
  exact G.directed_zero V c d hne M a r

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
