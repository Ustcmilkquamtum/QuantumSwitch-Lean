import Accuracy.Optimal.Shared.MeasurePairs

/-!
# Compression of a matrix of first derivatives

The entry i,j of a right column derivative is represented by the
transposed measured entry j,i. Pairing against an arbitrary matrix
exhibits the compression directly, with the full spectator projection
kept on both sides of the multiplication symbol.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Layers
open Gaussian Shared

variable (L : Layers) {T X I : Type} [Fintype T] [DecidableEq T] [Fintype X] [Fintype I]

def markedSum (l r : I → T) (B : I → CMatrix X) (M : Matrix (L.Space T) X ℂ) :
    Matrix (L.Space T) X ℂ :=
  ∑ i, L.gen (Matrix.single (l i) (r i) 1) * (M * (B i)ᵀ)

def symbolSum (l r : I → T) (B : I → CMatrix X) (x : T × T → ℂ) : CMatrix X :=
  ∑ i, collectiveK x (r i) (l i) • B i

theorem markedSum_pair (l r : I → T) (hne : ∀ i, l i ≠ r i)
    (B : I → CMatrix X) (M N : Matrix (L.Space T) X ℂ) :
    let f (x : T × T → ℂ) :=
      ((L.measureIso x * N)ᴴ * (L.measureIso x * M * (symbolSum l r B x)ᵀ)).trace.re
    Integrable f (standard (T × T)) ∧
      (∫ x, f x ∂standard (T × T)) = (Nᴴ * L.markedSum l r B M).trace.re := by
  let g (i : I) (x : T × T → ℂ) :=
    ((L.measureIso x * N)ᴴ * (collectiveK x (r i) (l i) •
      (L.measureIso x * (M * (B i)ᵀ)))).trace.re
  have hi (i : I) : Integrable (g i) (standard (T × T)) :=
    (L.measuredMass_cross (M * (B i)ᵀ) N (hne i)).1
  intro f
  have he : f = fun x => ∑ i, g i x := by
    funext x
    simp only [f,g,symbolSum,transpose_sum,transpose_smul,Matrix.mul_sum,Matrix.mul_smul,
      trace_sum,Complex.re_sum,Matrix.mul_assoc]
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ fun i _ => hi i,markedSum,Matrix.mul_sum,trace_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => (L.measuredMass_cross (M * (B i)ᵀ) N (hne i)).2

theorem markedSum_bound [DecidableEq X] (l r : I → T) (hne : ∀ i, l i ≠ r i)
    (B : I → CMatrix X) (M : Matrix (L.Space T) X ℂ)
    {g : (T × T → ℂ) → ℝ} (h : ∀ x, ‖symbolSum l r B x‖^2 ≤ g x)
    (hi : Integrable (fun x => g x * L.measuredMass M x) (standard (T × T))) :
    hsMass (L.markedSum l r B M) ≤
      ∫ x, g x * L.measuredMass M x ∂standard (T × T) := by
  let N := L.markedSum l r B M
  let f (x : T × T → ℂ) :=
    ((L.measureIso x * N)ᴴ * (L.measureIso x * M * (symbolSum l r B x)ᵀ)).trace.re
  have hf : Integrable f (standard (T × T)) := (L.markedSum_pair l r hne B M N).1
  have hh (x : T × T → ℂ) :
      2 * f x ≤ L.measuredMass N x + g x * L.measuredMass M x := by
    refine le_trans (hsMass_pair _ _) (add_le_add le_rfl ?_)
    exact (hsMass_output (L.measureIso x * M) (symbolSum l r B x)).trans
      (mul_le_mul_of_nonneg_right (h x) (L.measuredMass_nonneg M x))
  have he := integral_mono (hf.const_mul (2 : ℝ)) ((L.measuredMass_mean N).1.add hi) hh
  have hx : (∫ x, f x ∂standard (T × T)) = hsMass N := (L.markedSum_pair l r hne B M N).2
  change hsMass N ≤ _
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,hx,integral_add (L.measuredMass_mean N).1 hi,
    (L.measuredMass_mean N).2] at he
  linarith

end QuantumSwitch.Accuracy.Optimal.Moments.Layers
