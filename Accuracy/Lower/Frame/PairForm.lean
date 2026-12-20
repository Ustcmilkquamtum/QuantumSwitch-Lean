import Accuracy.Lower.Frame.ReplaceMap

/-!
# Local mixed Gram matrix as a linear functional

Fixing any two vectors with unchanged suffix leaves only one local
matrix to evaluate. Summing a resolution of the identity in this
functional gives the sum of the incoming coordinate scores.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped ComplexConjugate

variable {T X Y : Register} {n : ℕ} {E R : Type} [Fintype E] [Fintype R]
  [DecidableEq R] [Nonempty E] {C : Comb T X Y n} {b : Base T E n}
  {s : Fin n} {u v : Space C E R → ℂ}

private def entryForm (x y : X) (L : CMatrix T →ₗ[ℂ] CMatrix X) : CMatrix T →ₗ[ℂ] ℂ where
  toFun M := L M x y
  map_add' M N := by simp
  map_smul' a M := by simp

theorem pairForm (hu : u ∈ sector C R (b.before s.val))
    (hv : v ∈ sector C R (b.before s.val)) :
    ∃ L : CMatrix T →ₗ[ℂ] ℂ, ∀ F G : E → CMatrix T,
      overlap (replaceMap C R b s F u) (replaceMap C R b s G v) = L (innerStep F G) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨A,hA,r,x,rfl⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨B,hB,t,y,rfl⟩
      obtain ⟨L,hL⟩ := gram_local C A B s (by
        intro j hj
        rw [hA j (le_of_lt hj), hB j (le_of_lt hj), b.iso])
      by_cases h : r = t
      · exact ⟨entryForm (X := X) x y L, fun F G => by
          rw [replaceMap_atom hA, replaceMap_atom hB, atom_pair, ite_eq_left h, hL]
          rfl⟩
      · exact ⟨0, fun F G => by
          rw [replaceMap_atom hA, replaceMap_atom hB, atom_pair, ite_eq_right h]
          rfl⟩
    | zero => exact ⟨0,fun F G => by simp⟩
    | add _ _ _ _ hi hj =>
      obtain ⟨L,hL⟩ := hi
      obtain ⟨M,hM⟩ := hj
      exact ⟨L+M, fun F G => by rw [map_add, overlap_add_right, hL, hM]; rfl⟩
    | smul z _ _ hi =>
      obtain ⟨L,hL⟩ := hi
      exact ⟨z • L, fun F G => by rw [map_smul, overlap_smul_right, hL]; rfl⟩
  | zero => exact ⟨0,fun F G => by simp⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨L,hL⟩ := hi
    obtain ⟨M,hM⟩ := hj
    exact ⟨L+M, fun F G => by rw [map_add, overlap_add_left, hL, hM]; rfl⟩
  | smul z _ _ hi =>
    obtain ⟨L,hL⟩ := hi
    exact ⟨conj z • L, fun F G => by rw [map_smul, overlap_smul_left, hL]; rfl⟩

theorem replaceMap_self (hu : u ∈ sector C R (b.before s.val)) :
    replaceMap C R b s (b.family s) u = u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨A,hA,r,x,rfl⟩
    rw [replaceMap_atom hA, ← hA s le_rfl, Function.update_eq_self]
  | zero => rw [map_zero]
  | add _ _ _ _ hi hj => rw [map_add, hi, hj]
  | smul _ _ _ hi => rw [map_smul, hi]

variable [DecidableEq E]

/-- A rank-one readout of the target before the specified occurrence. -/
def peek (e : E) (x i : T) : E → CMatrix T :=
  fun a => if e = a then Matrix.single x i 1 else 0

omit [Nonempty E] in
theorem peek_gram (e : E) (x i j : T) :
    innerStep (peek e x i) (peek e x j) = Matrix.single i j 1 := by
  rw [innerStep, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · ext u v
    simp [peek, Matrix.mul_apply, Matrix.single_apply, ite_and, eq_comm]
    split_ifs <;> rfl
  · intro a _ ha
    simp [peek, Ne.symm ha]

theorem peek_sum (hu : u ∈ sector C R (b.before s.val)) (e : E) (x : T) :
    ∑ i, weight (replaceMap C R b s (peek e x i) u) = weight u := by
  obtain ⟨L,hL⟩ := pairForm hu hu
  have he : ∑ i, innerStep (peek e x i) (peek e x i) = innerStep (b.family s) (b.family s) := by
    rw [b.iso]
    simp_rw [peek_gram]
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and, eq_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← overlap_self, hL]
  rw [← map_sum, he, ← hL, replaceMap_self hu]

end QuantumSwitch.Accuracy.Lower.Frame
