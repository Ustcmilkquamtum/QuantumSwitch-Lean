import Paper.Lower.Environment.Symmetry

/-!
# The positive sum over symmetric or alternating subsets dominates the long-shape cutoff
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Equiv Young Young.Orbit
open scoped MatrixOrder ComplexOrder

variable {s k : ℕ} {R : Type} [Fintype R] [DecidableEq R] {a : ℝ}

def permuteSubsets (k : ℕ) (g : Perm (Fin s)) : Perm (Subsets s k) where
  toFun S := ⟨S.val.image g, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    (Finset.card_image_of_injective _ g.injective).trans (subset_card S)⟩⟩
  invFun S := ⟨S.val.image g.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    (Finset.card_image_of_injective _ g.symm.injective).trans (subset_card S)⟩⟩
  left_inv S := by apply Subtype.ext; simp [Finset.image_image]
  right_inv S := by apply Subtype.ext; simp [Finset.image_image]

variable {P : Subsets s k → CMatrix (Words s R)}
  (h : ∀ S, Tests a S.val (P S))

section Covariance

include h

theorem tests_forward (g : Perm (Fin s)) (S : Subsets s k) :
    P (permuteSubsets k g S) * wires R s g * P S = wires R s g * P S := by
  refine matrix_ext fun v => ?_
  simp only [← Matrix.mulVec_mulVec]
  exact (h _).fixed _ (((h S).image v).map g)

theorem tests_intertwine (g : Perm (Fin s)) (S : Subsets s k) :
    P (permuteSubsets k g S) * wires R s g = wires R s g * P S := by
  have hb := tests_forward h g⁻¹ (permuteSubsets k g S)
  have he : permuteSubsets k g⁻¹ = (permuteSubsets k g).symm := rfl
  rw [he, Equiv.symm_apply_apply] at hb
  have ha := congrArg Matrix.conjTranspose hb
  simp only [Matrix.conjTranspose_mul, wires_unitary R s g⁻¹, inv_inv, (h _).adj,
    ← Matrix.mul_assoc] at ha
  exact ha.symm.trans (tests_forward h g S)

theorem tests_sum_perm (g : Perm (Fin s)) :
    Commute (∑ S, P S) (wires R s g) := by
  unfold Commute SemiconjBy
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Equiv.sum_comp (permuteSubsets k g)]
  exact Finset.sum_congr rfl fun S _ => tests_intertwine h g S

end Covariance

theorem commutes_subset {S : Finset (Fin s)} {M B : CMatrix (Words s R)}
    (hM : Tests a S M) (hB : Bᴴ = B) (hc : ∀ g, Commute B (wires R s g)) :
    Commute B M := by
  refine commutes_test hB hM.adj fun v => hM.fixed _ ?_
  intro i hi j hj hij
  rw [Young.S, Matrix.mulVec_mulVec, ← (hc (swap i j)).eq, ← Matrix.mulVec_mulVec,
    show wires R s (swap i j) *ᵥ M *ᵥ v = a • (M *ᵥ v) from hM.image v i hi j hj hij,
    Matrix.mulVec_smul]

include h in
theorem central_bound {Q : CMatrix (Words s R)} (hq : IsTest Q)
    (hc : ∀ g, Commute Q (wires R s g))
    (hr : LinearMap.range Q.toLin' ≤ symmetrySpan (wires R s) a k) : Q ≤ ∑ S, P S := by
  have hs : (∑ S, P S)ᴴ = ∑ S, P S := by
    rw [Matrix.conjTranspose_sum]
    simp only [(h _).adj]
  refine sum_dominates hq (fun S => (h S).toIsTest)
    (fun S => commutes_subset (h S) hs (tests_sum_perm h))
    (fun S => commutes_subset (h S) hq.adj hc) ?_
  intro v hv
  have ho (w : Words s R → ℂ) (hw : w ∈ symmetrySpan (wires R s) a k) :
      overlap v w = 0 := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨S,hS,hs⟩ := hw
      let U : Subsets s k := ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hS⟩⟩
      rw [← (h U).fixed w hs, adjoint_pair, (h U).adj, hv, overlap_zero_left]
    | zero => simp
    | add _ _ _ _ hx hy => rw [overlap_add_right,hx,hy,add_zero]
    | smul z _ _ hx => rw [overlap_smul_right,hx,mul_zero]
  have hw := ho (Q *ᵥ v) (hr ⟨v,rfl⟩)
  rw [test_expectation hq, Complex.ofReal_eq_zero] at hw
  exact zero_of_weight hw

end

end QuantumSwitch.Paper.Lower.Environment
