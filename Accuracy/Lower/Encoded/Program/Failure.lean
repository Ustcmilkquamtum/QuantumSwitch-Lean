import Accuracy.Lower.Encoded.Program.Family

/-!
# Exact failure completion and its quadratic remainder
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

open scoped MatrixOrder ComplexOrder

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    {K : I → Matrix Y X ℂ} {a : ℝ}

def stack (K : I → Matrix Y X ℂ) : Matrix (I × Y) X ℂ :=
  Matrix.of fun p x => K p.1 p.2 x

theorem Limited.stacked (h : Limited a K) : Bound a (stack K) := by
  intro v
  rw [weight_prod]
  exact h v

omit [Fintype X] in
theorem stack_effect (K : I → Matrix Y X ℂ) : (stack K)ᴴ * stack K = effect K := by
  ext x y
  simp only [effect,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,stack,
    Matrix.of_apply,Fintype.sum_prod_type]

theorem Limited.effect_bound (h : Limited a K) (ha : 0 ≤ a) : Bound (a^2) (effect K) := by
  rw [sq,← stack_effect]
  exact h.stacked.comp (h.stacked.adjoint ha) ha

variable [DecidableEq X]

def failure (K : I → Matrix Y X ℂ) : CMatrix X := psdSqrt (1 - effect K)

theorem failure_self (K : I → Matrix Y X ℂ) : (failure K)ᴴ = failure K :=
  (psdSqrt_isHermitian _).eq

theorem failure_square (h : Limited a K) (ha : a ≤ 1) :
    failure K * failure K = 1 - effect K := by
  apply psdSqrt_mul_self_of_posSemidef
  rw [← Matrix.nonneg_iff_posSemidef,sub_nonneg,← stack_effect]
  exact (h.mono ha).stacked.le_one

theorem one_plus_energy {D : CMatrix X} (hD : D.PosSemidef) (x : X → ℂ) :
    weight x ≤ weight ((1+D) *ᵥ x) := by
  have h := overlap_re_le x ((1+D) *ᵥ x)
  rw [Matrix.add_mulVec,Matrix.one_mulVec,overlap_add_right,overlap_self,Complex.add_re,
    Complex.ofReal_re] at h
  have he : 0 ≤ overlap x (D *ᵥ x) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2 x
  rw [Matrix.add_mulVec,Matrix.one_mulVec]
  linarith only [h,(Complex.nonneg_iff.mp he).1]

theorem failure_remainder (h : Limited a K) (ha : 0 ≤ a) (h₁ : a ≤ 1) :
    Bound (a^2) (1 - failure K) := by
  intro x
  have he : (1 + failure K) * (1 - failure K) = effect K := by
    rw [add_mul,mul_sub (failure K),mul_one,one_mul,failure_square h h₁]
    abel
  refine (one_plus_energy (D := failure K) (psdSqrt_pos _) _).trans ?_
  rw [Matrix.mulVec_mulVec,he]
  exact h.effect_bound ha x

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
