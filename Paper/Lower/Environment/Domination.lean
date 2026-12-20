import Paper.Lower.Reverse.Projection
import QuantumSwitch.Young.Bounds

/-!
# Dominating a projector by a commuting sum of tests
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open scoped ComplexOrder MatrixOrder

variable {E I : Type} [Fintype E]

theorem positive_weight {v : E → ℂ} (h : v ≠ 0) : 0 < weight v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,by
    have : 0 < ‖v i‖ := norm_pos_iff.mpr hi
    positivity⟩

theorem zero_of_weight {v : E → ℂ} (h : weight v = 0) : v = 0 :=
  by_contra fun hv => (positive_weight hv).ne' h

structure IsTest (M : CMatrix E) : Prop where
  adj : Mᴴ = M
  sq : M * M = M

variable [DecidableEq E]

theorem test_action {M : CMatrix E} (h : IsTest M) : Projector M.toLin' := by
  constructor
  · intro u v
    change overlap u (M *ᵥ v) = overlap (M *ᵥ u) v
    rw [adjoint_pair, h.adj]
  · intro v
    change M *ᵥ M *ᵥ v = M *ᵥ v
    rw [Matrix.mulVec_mulVec, h.sq]

theorem test_expectation {M : CMatrix E} (h : IsTest M) (v : E → ℂ) :
    overlap v (M *ᵥ v) = (weight (M *ᵥ v) : ℂ) := (test_action h).expectation v

theorem test_bound {M : CMatrix E} (h : IsTest M) (v : E → ℂ) :
    weight (M *ᵥ v) ≤ weight v := (test_action h).bound v

theorem matrix_ext {M N : CMatrix E} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem commutes_test {M P : CMatrix E} (hM : Mᴴ = M) (hP : Pᴴ = P)
    (h : ∀ v, P *ᵥ M *ᵥ P *ᵥ v = M *ᵥ P *ᵥ v) : Commute M P := by
  have he : P * M * P = M * P := matrix_ext fun v => by
    simp only [← Matrix.mulVec_mulVec]
    exact h v
  have ha := congrArg Matrix.conjTranspose he
  simp only [Matrix.conjTranspose_mul, hM,hP, ← Matrix.mul_assoc] at ha
  exact he.symm.trans ha

variable [Fintype I] {P : I → CMatrix E} {A : CMatrix E}

private theorem eigen_diff (hA : IsTest A) (hP : ∀ i, IsTest (P i))
    {v : E → ℂ} {t : ℝ} (he : (A - ∑ i, P i) *ᵥ v = t • v) :
    weight (A *ᵥ v) - (∑ i, weight (P i *ᵥ v)) = t * weight v := by
  have hh := congrArg (overlap v) he
  rw [Matrix.sub_mulVec, Matrix.sum_mulVec, overlap_sub_right, overlap_sum_right,
    test_expectation hA] at hh
  apply Complex.ofReal_injective
  change _ = overlap v ((t : ℂ) • v) at hh
  simp only [test_expectation (hP _), overlap_smul_right, overlap_self] at hh
  simpa using hh

/-- If the sum commutes with the individual tests, its nonzero eigenvalues
are at least one. No pairwise commutativity of the tests is required. -/
theorem sum_dominates (hA : IsTest A) (hP : ∀ i, IsTest (P i))
    (hc : ∀ i, Commute (∑ j, P j) (P i)) (ha : ∀ i, Commute A (P i))
    (hk : ∀ v, (∀ i, P i *ᵥ v = 0) → A *ᵥ v = 0) :
    A ≤ ∑ i, P i := by
  have hh : (A - ∑ i, P i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hA.adj, Matrix.conjTranspose_sum]
    simp only [(hP _).adj]
  suffices A - ∑ i, P i ≤ (0 : ℝ) • (1 : CMatrix E) by simpa using this
  apply Young.le_of_eigen hh
  intro t v hv he
  by_cases hz : ∀ i, P i *ᵥ v = 0
  · have h := eigen_diff hA hP he
    simp only [hk v hz, hz, weight_zero, sub_zero, Finset.sum_const_zero] at h
    exact nonpos_of_mul_nonpos_left (le_of_eq h.symm) (positive_weight hv)
  · push Not at hz
    obtain ⟨i,hi⟩ := hz
    let w := P i *ᵥ v
    have he' : (A - ∑ j, P j) *ᵥ w = t • w := by
      change (A - ∑ j, P j) *ᵥ P i *ᵥ v = _
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, (ha i).eq, (hc i).eq, ← Matrix.mul_sub,
        ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]
    have hw : P i *ᵥ w = w := by
      unfold w
      rw [Matrix.mulVec_mulVec, (hP i).sq]
    apply nonpos_of_mul_nonpos_left _ (positive_weight hi)
    change t * weight w ≤ 0
    rw [← eigen_diff hA hP he', sub_nonpos]
    refine (test_bound hA w).trans ?_
    have h := Finset.single_le_sum (f := fun j => weight (P j *ᵥ w))
      (fun _ _ => weight_nonneg _) (Finset.mem_univ i)
    rwa [hw] at h

end

end QuantumSwitch.Paper.Lower.Environment
