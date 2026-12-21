import Accuracy.Optimal.Shared.Split
import Accuracy.Optimal.Shared.MaskAction

/-! # Coherent removal of the positions of a subset -/

open Equiv Matrix QIT
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young

variable {T : Type} [DecidableEq T] {n : ℕ}

def removeRow (s : Finset (Fin n)) (v : T → ℂ) :
    Matrix (Words (n-s.card) T) (Words n T) ℂ :=
  Matrix.of fun r x =>
    if r = x ∘ outside s then ∏ i ∈ s, conj (v (x i)) else 0

theorem removeRow_adjoint (s : Finset (Fin n)) (v : T → ℂ)
    (x : Words n T) (r : Words (n-s.card) T) :
    (removeRow s v)ᴴ x r = if r = x ∘ outside s then ∏ i ∈ s, v (x i) else 0 := by
  simp [removeRow,conjTranspose_apply,apply_ite (star : ℂ → ℂ)]

variable [Fintype T]

theorem removeRow_entry (s : Finset (Fin n)) (v : T → ℂ)
    (A : CMatrix (Words (n-s.card) T)) (x y : Words n T) :
    ((removeRow s v)ᴴ * A * removeRow s v) x y =
      (∏ i ∈ s, v (x i)) * A (x ∘ outside s) (y ∘ outside s) *
        ∏ i ∈ s, conj (v (y i)) := by
  simp only [Matrix.mul_apply,removeRow_adjoint,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [removeRow,mul_ite]

theorem removeRow_pullback (s : Finset (Fin n)) (v : T → ℂ) (A : CMatrix T) :
    (removeRow s v)ᴴ * wordPower (n-s.card) A * removeRow s v =
      masked s (ray v) * masked sᶜ A := by
  ext x y
  rw [removeRow_entry,masked_mul_compl,wordPower,Words.tensor_entry,Words.tensor_entry,
    ← Finset.prod_mul_prod_compl s]
  have he :
      (∏ i ∈ s, (if i ∈ s then ray v else A) (x i) (y i)) =
        (∏ i ∈ s, v (x i)) * ∏ i ∈ s, conj (v (y i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]; rfl
  have hf :
      (∏ i ∈ sᶜ, (if i ∈ s then ray v else A) (x i) (y i)) =
        ∏ i, A ((x ∘ outside s) i) ((y ∘ outside s) i) := by
    rw [← prod_outside]
    exact Finset.prod_congr rfl fun i _ => by rw [ite_eq_right (outside_notMem s i)]; rfl
  rw [he,hf,mul_right_comm]

theorem removeRow_effect (s : Finset (Fin n)) (v : T → ℂ) :
    (removeRow s v)ᴴ * removeRow s v = masked s (ray v) := by
  simpa only [wordPower_one,Matrix.mul_one,masked_one] using
    removeRow_pullback s v (1 : CMatrix T)

theorem removeRow_tensor_entry (s : Finset (Fin n)) (v : T → ℂ) (A : CMatrix T)
    (r : Words (n-s.card) T) (x : Words n T) :
    (removeRow s v * wordPower n A) r x =
      (∏ i ∈ s, conj ((Aᴴ *ᵥ v) (x i))) * wordPower (n-s.card) A r (x ∘ outside s) := by
  rw [Matrix.mul_apply,← Equiv.sum_comp (split T s).symm,Fintype.sum_prod_type]
  have he (u : Words s.card T) (y : Words (n-s.card) T) :
      removeRow s v r ((split T s).symm (u,y)) * wordPower n A ((split T s).symm (u,y)) x =
        if r = y then
          ((∏ i, conj (v (u i)) * A (u i) (x (inside s i))) *
           wordPower (n-s.card) A r (x ∘ outside s)) else 0 := by
    have hr : (split T s).symm (u,y) ∘ outside s = y := by ext; simp
    rw [removeRow,Matrix.of_apply,hr]
    split
    · rename_i e
      subst y
      rw [wordPower,Words.tensor_entry,← Finset.prod_mul_prod_compl s,
        ← prod_inside s,← prod_inside s,← prod_outside,Finset.prod_mul_distrib]
      simp only [split_symm_inside,split_symm_outside,wordPower,Words.tensor_entry,
        Function.comp_apply,mul_assoc]
    · rw [zero_mul]
  simp_rw [he]
  rw [← prod_inside]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.sum_mul]
  congr 1
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,conjTranspose_apply,
    starRingEnd_apply,star_star,mul_comm]
  rw [Fintype.prod_sum]

theorem removeRow_tensor (s : Finset (Fin n)) (v : T → ℂ) (A : CMatrix T) :
    removeRow s v * wordPower n A =
      wordPower (n-s.card) A * removeRow s (Aᴴ *ᵥ v) := by
  ext r x
  rw [removeRow_tensor_entry]
  simp [Matrix.mul_apply,removeRow,mul_ite,mul_comm]

end QuantumSwitch.Accuracy.Optimal.Shared
