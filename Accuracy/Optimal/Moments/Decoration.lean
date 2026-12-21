import Accuracy.Optimal.Moments.Stack
import Accuracy.Optimal.Moments.GramFlow

/-! # Polynomial weights on free indices and the diagonal response -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {C : Couple k H} {c₀ e₀ : Bit} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

def decorate (c : Bit) (E : CMatrix (Data k) → CMatrix X)
    (K : CMatrix (Data k)) : CMatrix (twice k X) :=
  corner c K ⊗ₖ ((1 : CMatrix (Fin k)) ⊗ₖ E K)

structure Decoration (c : Bit) (n : ℕ) (E : CMatrix (Data k) → CMatrix X) : Prop where
  poly : PolyK E
  adj : ∀ x, (E (collectiveK x))ᴴ = E (collectiveK x)
  flat : ∀ {e : Bit}, c ≠ e → ∀ (i j : Fin k) K, Tangent (fun z => E (flowAt (c,i) (e,j) K z)) 0
  active : ∃ J : Fin k → Fin k → CMatrix X, Bound ((n:ℝ)^2) (stack J) ∧
    ∀ (i j : Fin k) K, Tangent (fun z => E (flowAt (c,i) (c,j) K z)) (E K * J i j)

theorem bare (c : Bit) (X : Register) :
    Decoration (k := k) (X := X) c 0 (fun _ => 1) where
  poly := PolyK.const _
  adj _ := Matrix.conjTranspose_one
  flat _ _ _ _ := Tangent.constant _
  active := by
    refine ⟨0,?_,fun i j K => ?_⟩
    · have hh : stack (X := X) (k := k) 0 = 0 := by ext; rfl
      rw [hh]
      intro v
      simp [weight]
    simpa using Tangent.constant (1 : CMatrix X)

theorem Decoration.next (h : Decoration c₀ n E) : Decoration c₀ (n+1) (decorate c₀ E) where
  poly := (corner_poly _).kron ((PolyK.const _).kron h.poly)
  adj x := by
    have he : (corner c₀ (collectiveK x))ᴴ = corner c₀ (collectiveK x) := by
      rw [corner,Matrix.conjTranspose_submatrix,collectiveK,(Matrix.posSemidef_conjTranspose_mul_self (array x)).isHermitian.eq]
    rw [decorate,Matrix.conjTranspose_kronecker,he,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,h.adj]
  flat he i j K := by
    have ht := (corner_other he K i j).kron ((h.flat he i j K).tensor_left (Fin k))
    simpa only [Matrix.kronecker_zero,Matrix.zero_kronecker,zero_add] using! ht
  active := by
    obtain ⟨J,hJ,hd⟩ := h.active
    refine ⟨extendGen J,stack_bound hJ,?_⟩
    intro i j K
    have ht := (corner_same c₀ K i j).kron ((hd i j K).tensor_left (Fin k))
    simp only [flowAt_zero] at ht
    unfold decorate extendGen
    rw [Matrix.mul_add,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.mul_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
    exact ht

end QuantumSwitch.Accuracy.Optimal.Moments
