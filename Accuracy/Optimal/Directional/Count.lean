import Accuracy.Optimal.Directional.Budget
import Accuracy.Optimal.Moments.Extract

/-!
# The joint X,Y count as a projective measurement

An outcome is the exact set of passing sites. The generating function
of its cardinality is the tensor power of a single positive test.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

namespace Count

variable {T : Type} [Fintype T] [DecidableEq T] {P : CMatrix T}

/-- Projection for the exact set of sites at which P passes. -/
def pattern (P : CMatrix T) (s : Finset (Fin n)) :=
  Words.tensor (fun j => if j ∈ s then P else 1-P)

theorem projection (h : IsStarProjection P) (s : Finset (Fin n)) :
    IsStarProjection (pattern P s) := by
  have ha : Pᴴ = P := h.isSelfAdjoint
  have hb : (1-P)ᴴ = 1-P := h.one_sub.isSelfAdjoint
  constructor
  · change pattern P s * pattern P s = pattern P s
    rw [pattern,Words.tensor_mul]
    congr 1
    funext i
    by_cases hi : i ∈ s
    · simp only [ite_eq_left hi,h.isIdempotentElem.eq]
    simp only [ite_eq_right hi,h.one_sub.isIdempotentElem.eq]
  · change (pattern P s)ᴴ = pattern P s
    rw [pattern,Words.tensor_adjoint]
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [hi,ha,hb]

theorem distinct (h : IsStarProjection P) (s t : Finset (Fin n)) (hne : s ≠ t) :
    pattern P s * pattern P t = 0 := by
  have hx : ∃ i : Fin n, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra! hh
    exact hne (Finset.ext hh)
  obtain ⟨i,hi⟩ := hx
  rw [pattern,pattern,Words.tensor_mul]
  ext x y
  rw [Words.tensor_entry,Matrix.zero_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  by_cases hs : i ∈ s
  · have ht : i ∉ t := fun ht => hi ⟨fun _ => ht,fun _ => hs⟩
    rw [ite_eq_left hs,ite_eq_right ht,mul_sub,mul_one,h.isIdempotentElem.eq,sub_self]
    rfl
  have ht : i ∈ t := by
    by_contra he
    exact hi (iff_of_false hs he)
  rw [ite_eq_right hs,ite_eq_left ht,sub_mul,one_mul,h.isIdempotentElem.eq,sub_self]
  rfl

omit [Fintype T] in
theorem patterns (n : ℕ) (P : CMatrix T) :
    ∑ s : Finset (Fin n), pattern P s = 1 := by
  rw [show ∑ s : Finset (Fin n), pattern P s = power n (P + (1-P))
    from (tensor_distribute n _ _).symm]
  rw [show P + (1-P) = 1 by abel,power_one]

omit [Fintype T] in
theorem weighted_pattern (P : CMatrix T) (s : Finset (Fin n)) (a : ℂ) :
    a^s.card • pattern P s = Words.tensor (fun j => if j ∈ s then a • P else 1-P) := by
  ext x y
  rw [pattern,Matrix.smul_apply,smul_eq_mul,Words.tensor_entry,Words.tensor_entry]
  rw [← Finset.prod_mul_prod_compl s,← Finset.prod_mul_prod_compl s
    (fun j => (if j ∈ s then a • P else 1-P) (x j) (y j)),← mul_assoc]
  congr 1
  · rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj => by simp [hj]
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.mem_compl.mp hj]

variable {X : Register}

/-- Probability of the outcome s, with the outside register untouched. -/
def probability (P : CMatrix T) (f : Words n T × X → ℂ) (s : Finset (Fin n)) :=
  weight ((pattern P s ⊗ₖ (1 : CMatrix X)) *ᵥ f)

theorem probability_eq (h : IsStarProjection P) (f : Words n T × X → ℂ)
    (s : Finset (Fin n)) :
    probability P f s = energy (pattern P s ⊗ₖ (1 : CMatrix X)) f := by
  have ha : (pattern P s)ᴴ = pattern P s := (projection h s).isSelfAdjoint
  rw [probability,← energy_gram,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,ha,(projection h s).isIdempotentElem.eq,Matrix.one_mul]

theorem generating (h : IsStarProjection P) (f : Words n T × X → ℂ) (a : ℝ) :
    (∑ s : Finset (Fin n), a^s.card * probability P f s) =
      energy (power n (1 + (a-1) • P) ⊗ₖ (1 : CMatrix X)) f := by
  have he : power n (1 + (a-1) • P) =
      ∑ s : Finset (Fin n), a^s.card • pattern P s := by
    have hi : 1 + (a-1) • P = (a:ℂ) • P + (1-P) := by
      rw [sub_smul,one_smul,Complex.coe_smul]
      abel
    rw [hi]
    simp_rw [← Complex.coe_smul,Complex.ofReal_pow,weighted_pattern]
    exact tensor_distribute _ _ _
  have ht : (∑ s : Finset (Fin n), a^s.card • pattern P s) ⊗ₖ (1 : CMatrix X) =
      ∑ s : Finset (Fin n), a^s.card • (pattern P s ⊗ₖ (1 : CMatrix X)) := by
    simp_rw [← Matrix.smul_kronecker]
    ext
    simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]
  rw [he,ht,energy_sum]
  simp only [energy_scalar,probability_eq h]

theorem total (h : IsStarProjection P) (f : Words n T × X → ℂ) :
    ∑ s, probability P f s = weight f := by
  simpa only [one_pow,one_mul,sub_self,zero_smul,add_zero,power_one,
    Matrix.one_kronecker_one,energy_one] using generating h f 1

end Count

end QuantumSwitch.Accuracy.Optimal.Directional
