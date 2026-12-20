import QuantumSwitch.Stinespring.Applications.Learning.Provider

/-!
# Matching the Kraus promise to the Choi rank

The precise resource condition allows any family with at most k operators.
A spectral factorization uses one column per nonzero eigenvalue. Conversely
the vectorized Kraus operators give a Gram factorization of the Choi matrix.
-/

namespace QuantumSwitch.Learning

open QIT Matrix
open scoped ComplexConjugate ComplexOrder

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] (A : Channel T T)

def HasKraus (k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    ∃ K : I → CMatrix T, A.map = MatrixMap.ofKraus K

theorem kraus_rank_le {I : Type} [Fintype I] (K : I → CMatrix T)
    (h : A.map = MatrixMap.ofKraus K) :
    (MatrixMap.choi A.map).rank ≤ Fintype.card I := by
  let V : Matrix (T × T) I ℂ := Matrix.of fun p i => K i p.2 p.1
  have he : MatrixMap.choi A.map = V * Vᴴ := by
    rw [h,MatrixMap.choi_ofKraus]
    ext x y
    simp only [Matrix.mul_apply,V,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  rw [he,Matrix.rank_self_mul_conjTranspose]
  exact Matrix.rank_le_card_width _

theorem kraus_minimal : HasKraus A (MatrixMap.choi A.map).rank := by
  classical
  let h := A.completelyPositive
  let P := fun i => h.1.eigenvalues i ≠ 0
  let U := h.1.eigenvectorUnitary.val
  let sqRoot := fun i => (Real.sqrt (h.1.eigenvalues i) : ℂ)
  let F := fun (i : T × T) => Matrix.of fun y x => U (x,y) i * sqRoot i
  have hs : MatrixMap.choi (MatrixMap.ofKraus F) = MatrixMap.choi A.map := by
    refine Eq.trans ?_ h.1.spectral_theorem.symm
    rw [MatrixMap.choi_ofKraus]
    ext x y
    simp only [Matrix.sum_apply,Matrix.vecMulVec_apply,F,Matrix.of_apply]
    simp [Matrix.mul_apply,U,sqRoot,Matrix.diagonal]
    apply Finset.sum_congr rfl
    intro i _
    have ht : (Real.sqrt (h.1.eigenvalues i) : ℂ)^2 = (h.1.eigenvalues i : ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (h.eigenvalues_nonneg i)]
    rw [← ht]
    ring
  refine ⟨Subtype P,inferInstance,h.1.rank_eq_card_non_zero_eigs.ge,fun i => F i,?_⟩
  apply MatrixMap.choi_inj
  refine hs.symm.trans ?_
  rw [MatrixMap.choi_ofKraus,MatrixMap.choi_ofKraus,
    ← Fintype.sum_subtype_add_sum_subtype P]
  rw [Finset.sum_eq_zero (s := Finset.univ (α := Subtype (fun i => ¬ P i))),add_zero]
  · intro i _
    have hz : h.1.eigenvalues i.val = 0 := not_not.mp i.property
    ext x y
    simp [Matrix.vecMulVec,F,sqRoot,hz]

theorem kraus_iff (k : ℕ) : HasKraus A k ↔ (MatrixMap.choi A.map).rank ≤ k := by
  constructor
  · rintro ⟨I,hI,hk,K,hK⟩
    exact (kraus_rank_le A K hK).trans hk
  · intro h
    obtain ⟨I,hI,hr,K,hK⟩ := kraus_minimal A
    exact ⟨I,hI,hr.trans h,K,hK⟩

theorem promise_iff {D E : Register} {q k : ℕ} (C : DilationCircuit D E q) (ε : ℝ) :
    RankPromised C k ε ↔ ∀ N : Channel D D, HasKraus N k → Supplies C N ε := by
  simp only [RankPromised,kraus_iff]

end

end QuantumSwitch.Learning
