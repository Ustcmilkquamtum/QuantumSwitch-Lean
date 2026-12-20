import Accuracy.Lower.Encoded.Program.Complete

/-!
# Insertion, discarding, and program columns
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

open ProgrammedSwitch

variable {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

def cut (X : Type) [DecidableEq X] (h : H) : Matrix X (X × H) ℂ :=
  Matrix.of fun x y => if (x,h) = y then 1 else 0

theorem cut_iso : effect (cut X (H := H)) = 1 := by
  ext x y
  simp only [effect,Matrix.sum_apply,Matrix.mul_apply]
  trans ∑ p : X × H, star (cut X p.2 p.1 x) * cut X p.2 p.1 y
  · rw [Finset.sum_comm,Fintype.sum_prod_type]
    rfl
  · simp [cut,Matrix.one_apply,eq_comm]

theorem cut_insert (i : H) (v : H → ℂ) :
    cut X i * insert X v = v i • (1 : CMatrix X) := by
  ext x y
  simp only [Matrix.mul_apply,cut,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [ProgrammedSwitch.insert,Matrix.one_apply]

omit [Fintype X] in
theorem cut_sum (v : H → ℂ) :
    ∑ i, conj (v i) • cut X i = (insert X v)ᴴ := by
  ext x ⟨y,i⟩
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply,cut,ProgrammedSwitch.insert]
  · simp [Matrix.sum_apply,cut,ProgrammedSwitch.insert,h,Ne.symm h]

omit [DecidableEq H] in
theorem insert_weight (v : H → ℂ) (u : X → ℂ) :
    weight (insert X v *ᵥ u) = weight v * weight u := by
  simp only [weight,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,ProgrammedSwitch.insert,Matrix.of_apply,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,norm_mul,mul_pow]
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul]

omit [DecidableEq H] in
theorem insert_limited (V : CMatrix H) {a : ℝ}
    (ha : ∑ i, weight (V.col i) ≤ a) :
    Limited a (fun i => insert X (V.col i)) := by
  intro u
  simp only [insert_weight,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ha (weight_nonneg _)

theorem insert_factor {V : CMatrix H} {σ : QIT.State H} (hV : V * Vᴴ = σ.matrix) :
    Limited 1 (fun i => insert X (V.col i)) := by
  apply insert_limited
  apply le_of_eq
  apply Complex.ofReal_injective
  rw [← column_sum,hV,σ.trace_eq_one,Complex.ofReal_one]

omit [DecidableEq H] in
theorem insert_action (R : CMatrix H) (v : H → ℂ) :
    ((1 : CMatrix X) ⊗ₖ R) * insert X v = insert X (R *ᵥ v) := by
  ext ⟨x,i⟩ y
  by_cases h : x = y <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Matrix.mulVec,
      dotProduct,ProgrammedSwitch.insert,h]

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
