import Accuracy.Score.Purification
import Accuracy.Score.Family

/-!
# Hypotheses of the score lemma

V records the actual successful output, and the raw failure amplitudes
are the polynomials in D. Conditions are stated on their purifications,
not on an assumed approximation of the response derivative. The erasure
count is a first moment, to be bounded by the query isometries.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score.Family
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] (D : Family I) (A : D.J → Type)

abbrev Success := ∀ j, Matrix (I × Words (D.m j) I) (I × A j) ℂ

variable [∀ j, Fintype (A j)]

def total (K L : CMatrix I) (V : D.Success A) (j : D.J) :=
  V j * (V j)ᴴ + D.record K L j

def weights (K : CMatrix I) (V : D.Success A) : D.Weights :=
  fun j => overlap K (V j) * (overlap K (V j))ᴴ

structure Hypotheses (K L : CMatrix I) (w c ε p : ℝ) (n : ℕ) (V : D.Success A) : Prop where
  normalized : ∑ j, (D.total A K L V j).trace.re = w
  count : ∑ j, D.m j * (D.total A K L V j).trace.re ≤ 2 * n * p
  decoupled : ∑ j, traceNorm (decouple (D.total A K L V j)) ≤ c * Real.sqrt ε
  failure : ∑ j, (D.record K L j).trace.re ≤ (code L).trace.re + c * ε
  successful : ∑ j, mass (V j - projection K (V j)) ≤ c * ε

variable {D A} {K L : CMatrix I} {w c ε p : ℝ} {n : ℕ} {V : D.Success A}

theorem total_split (D : Family I) (A : D.J → Type) [∀ j, Fintype (A j)]
    (K L : CMatrix I) (V : D.Success A) (j : D.J) :
    (D.total A K L V j).trace.re = mass (V j) + (D.record K L j).trace.re := by
  rw [total, Matrix.trace_add, Complex.add_re, mass]

theorem record_nonneg (D : Family I) (K L : CMatrix I) (j : D.J) :
    0 ≤ (D.record K L j).trace.re :=
  (Complex.nonneg_iff.mp (failure_nonneg (D.F j) K L).posSemidef.trace_nonneg).1

omit [DecidableEq I] in
theorem weights_nonneg (K : CMatrix I) (V : D.Success A) (j : D.J) :
    0 ≤ D.weights A K V j := (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq I] in
theorem weights_mass (K : CMatrix I) (V : D.Success A) (j : D.J) :
    (D.weights A K V j).trace.re = mass (overlap K (V j)) := rfl

namespace Hypotheses
variable (h : D.Hypotheses A K L w c ε p n V)
include h

theorem split :
    ∑ j, mass (V j) + ∑ j, (D.record K L j).trace.re = w := by
  simpa only [total_split, Finset.sum_add_distrib] using h.normalized

theorem mass_sum (hw : w ≤ 1) : ∑ j, mass (V j) ≤ 1 := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun j _ => D.record_nonneg K L j)
  linarith [h.split]

theorem recovered (hk : 0 < (code K).trace.re) :
    ∑ j, mass (V j - projection K (V j)) +
      (code K).trace.re * ∑ j, (D.weights A K V j).trace.re +
      ∑ j, (D.record K L j).trace.re = w := by
  rw [← h.split, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [weights_mass, ← projection_mass, projection_pythagoras hk]

theorem weights_le (hw : w ≤ 1) (hk : 1/2 ≤ (code K).trace.re) :
    ∑ j, (D.weights A K V j).trace.re ≤ 2 := by
  have hr := h.recovered (by linarith)
  have hf := Finset.sum_nonneg (s := Finset.univ) (fun j _ => D.record_nonneg K L j)
  have he := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => mass_nonneg (V j - projection K (V j)))
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => mass_nonneg (overlap K (V j)))
  simp_rw [weights_mass] at hr ⊢
  nlinarith

theorem count_le (hk : 1/2 ≤ (code K).trace.re) :
    ∑ j, D.m j * (D.weights A K V j).trace.re ≤ 4 * n * p := by
  have he : ∑ j, D.m j * (D.weights A K V j).trace.re ≤
      2 * ∑ j, D.m j * (D.total A K L V j).trace.re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [weights_mass, total_split, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have ht := projection_pythagoras (show 0 < (code K).trace.re by linarith) (V j)
    rw [projection_mass] at ht
    nlinarith [mass_nonneg (overlap K (V j)), mass_nonneg (V j - projection K (V j)),
      D.record_nonneg K L j]
  linarith [h.count]

theorem success_error (hw : w ≤ 1) (hk : 0 < (code K).trace.re) :
    ∑ j, traceNorm (V j * (V j)ᴴ - code K ⊗ₖ D.weights A K V j) ≤
      2 * Real.sqrt (c * ε) := by
  let X := fun j => mass (V j)
  let Y := fun j => mass (V j - projection K (V j))
  have he (j : D.J) : traceNorm (V j * (V j)ᴴ - code K ⊗ₖ D.weights A K V j) ≤
      2 * (Real.sqrt (X j) * Real.sqrt (Y j)) := by
    rw [weights, ← projection_state, ← mul_assoc, two_mul]
    refine (purified_sub _ _).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) (Real.sqrt_nonneg _))
    exact (le_add_of_nonneg_left (mass_nonneg _)).trans (projection_pythagoras hk _).le
  refine (Finset.sum_le_sum (fun j _ => he j)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Real.sum_sqrt_mul_sqrt_le _ (fun j => mass_nonneg (V j))
    (fun j => mass_nonneg (V j - projection K (V j)))).trans ?_
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (by simpa using Real.sqrt_le_sqrt (h.mass_sum hw))).trans (Real.sqrt_le_sqrt h.successful)

theorem excess_le (hw : w ≤ 1) [Nonempty I] (ht : Test p K L)
    (hk : 0 < (code K).trace.re) :
    ∑ j, traceNorm (excess L (D.record K L j) (D.weights A K V j)) ≤
      c * Real.sqrt ε + 4 * Real.sqrt (c * ε) := by
  refine (Finset.sum_le_sum (fun j _ => excess_bound ht (V j * (V j)ᴴ)
    (D.record K L j) (D.weights A K V j))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add h.decoupled (by linarith [h.success_error hw hk])

end Hypotheses
end QuantumSwitch.Accuracy.Score.Family
