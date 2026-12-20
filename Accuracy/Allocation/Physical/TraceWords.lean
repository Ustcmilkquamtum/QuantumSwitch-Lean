import Accuracy.Allocation.Physical.Suffix
import Accuracy.Allocation.Model

/-! # Testing a coherent prefix or suffix in the output coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker

variable {A B X Y E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype E]

theorem trace_entries (F : CMatrix A) (U V : Matrix A B ℂ) :
    (F * U * Vᴴ).trace = ∑ a, ∑ b, F a b * (∑ k, star (V a k) * U b k) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

omit [Fintype Y] in
theorem column_dot (U V : Matrix X Y ℂ) (B : CMatrix X) (x y : Y) :
    (Uᴴ * B * V) x y = ∑ i, ∑ j, star (U i x) * B i j * V j y := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  exact Finset.sum_comm

omit [Fintype Y] in
theorem dot_suffix (S : Matrix B X ℂ) (U V : Matrix X Y ℂ) (x y : Y) :
    (∑ i, star ((S * U) i x) * (S * V) i y) = (Uᴴ * (Sᴴ * S) * V) x y := by
  have he : (∑ i, star ((S * U) i x) * (S * V) i y) = ((S * U)ᴴ * (S * V)) x y := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  rw [he,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype Y] in
theorem dot_suffix_pair (S S' : Matrix B X ℂ) (U V : Matrix X Y ℂ) (x y : Y) :
    (∑ i, star ((S * U) i x) * (S' * V) i y) = (Uᴴ * (Sᴴ * S') * V) x y := by
  have he : (∑ i, star ((S * U) i x) * (S' * V) i y) = ((S * U)ᴴ * (S' * V)) x y := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  rw [he,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable {r u : ℕ}

theorem trace_words (F : CMatrix (A × Words (r+u) E))
    (U V : Matrix (A × Words (r+u) E) B ℂ) :
    (F * U * Vᴴ).trace = ∑ a : A, ∑ x : Words r E, ∑ b : A,
      ∑ x' : Words r E, ∑ y : Words u E, ∑ y' : Words u E,
        F (a,join x y) (b,join x' y') *
          ∑ k, star (V (a,join x y) k) * U (b,join x' y') k := by
  rw [trace_entries]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_join]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv => lhs; arg 2; ext y; rw [sum_join]
  rw [Finset.sum_comm]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem extension_trace (F : CMatrix (A × Words r (Letter I)))
    (U : Matrix (A × Words (r+u) (Letter I)) B ℂ) :
    (extend u F * U * Uᴴ).trace = ∑ a : A, ∑ x : Words r (Letter I), ∑ b : A,
      ∑ x' : Words r (Letter I), F (a,x) (b,x') *
        ∑ y : Words u (Letter I), ∑ k, star (U (a,join x y) k) * U (b,join x' y) k := by
  rw [trace_words (r := r) (u := u)]
  simp only [extend,Matrix.of_apply,join_fst,join_snd,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  simp only [Finset.mul_sum]

theorem average_trace (F : CMatrix (I × Words r (Letter I)))
    (U : Matrix (Words (r+u) (Letter I)) B ℂ) :
    (averaged (extend u F) * U * Uᴴ).trace = ∑ a : I, ∑ x : Words r (Letter I),
      ∑ x' : Words r (Letter I), ((Fintype.card I : ℂ)⁻¹ * F (a,x) (a,x')) *
        ∑ y : Words u (Letter I), ∑ k, star (U (join x y) k) * U (join x' y) k := by
  rw [trace_entries]
  have ha (w v : Words (r+u) (Letter I)) :
      averaged (extend u F) w v = ∑ i, (Fintype.card I : ℂ)⁻¹ * extend u F (i,w) (i,v) := by
    simp [averaged,partialTraceA,Finset.mul_sum]
  simp only [ha,Finset.sum_mul]
  conv => lhs; arg 2; ext w; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_join]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv => lhs; arg 2; ext y; rw [sum_join]
  rw [Finset.sum_comm]
  simp only [extend,Matrix.of_apply,join_fst,join_snd,mul_ite,ite_mul,
    mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Finset.mul_sum]

end QuantumSwitch.Accuracy.Allocation.Physical
