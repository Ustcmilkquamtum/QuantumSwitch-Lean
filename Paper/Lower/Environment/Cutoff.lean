import Paper.Lower.Environment.Central
import Paper.Lower.Environment.Weight

/-!
# Reducing long rows and columns to tests on individual subsets
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Young Young.Orbit Equiv
open scoped MatrixOrder ComplexOrder

variable {R E Z : Type} [Fintype R] [DecidableEq R] {n s k : ℕ}

theorem complement_test {M : CMatrix R} (h : IsTest M) : IsTest (1-M) := by
  constructor
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h.adj]
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, h.sq, sub_self, sub_zero]

theorem complement_perm {M N : CMatrix R} (h : Commute M N) : Commute (1-M) N := by
  unfold Commute SemiconjBy
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,h.eq]

theorem rows_test : IsTest (rowCut R s k) :=
  ⟨rowCut_adjoint R s k,rowCut_square R s k⟩

theorem cols_test : IsTest (colCut R s k) :=
  ⟨cut_adjoint _ _,cut_square _ _⟩

theorem columns_sum (R : Type) [Fintype R] [DecidableEq R] (s k : ℕ) :
    colCut R s k = ∑ μ ∈ (shapes s).filter (fun μ => μ.colLen 0 ≤ k), schur R s μ := by
  apply ext_joint (wires_unitary R s)
  intro x v hv h
  have hx : Young.Weight (wires R s) x := ⟨v,hv,h⟩
  rw [colCut, cut_apply _ _ h, sum_mulVec]
  simp_rw [schur, fun μ => sector_apply (wires_unitary R s) μ h]
  change (if (diagram x).colLen 0 ≤ k then v else 0) = _
  classical
  simp [hx.size (wires_unitary R s)]

theorem columns_perm (g : Perm (Fin s)) : Commute (colCut R s k) (wires R s g) := by
  unfold Commute SemiconjBy
  rw [columns_sum, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => schur_perm R s μ g

theorem rows_cols : Commute (rowCut R s k) (colCut R s k) :=
  rowCut_natural _ (fun g => (columns_perm g).symm.eq) _

variable [Nonempty R] [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z]
  {T X Y : Register} (c : Comb T X Y n)
  (ι : R ↪ E) (e : Fin s ↪o Fin n) (v : Space c E Z → ℂ)

theorem subset_sum_bound {a : ℝ} {Q : CMatrix (Words s R)}
    {M : CMatrix (Words k R)} (h : Tests a Finset.univ M) (hq : IsTest Q)
    (hc : ∀ g, Commute Q (wires R s g))
    (hr : LinearMap.range Q.toLin' ≤ symmetrySpan (wires R s) a k)
    {b : ℝ} (hb : ∀ f : Fin k ↪o Fin s, weight (lift c ι (f.trans e) M v) ≤ b) :
    weight (lift c ι e Q v) ≤ s.choose k * b := by
  let P := fun S : Subsets s k => onChosen (enumerate S) M
  have hp : ∀ S, Tests a S.val (P S) := fun S => tests_subset S h
  refine (lift_sum_le c ι e v hq (fun S => (hp S).toIsTest)
    (central_bound hp hq hc hr)).trans ?_
  calc
    _ ≤ ∑ _ : Subsets s k, b := Finset.sum_le_sum fun S _ =>
      (subset_le (enumerate S) c ι e M v).trans (hb _)
    _ = _ := by simp [Subsets, Finset.card_powersetCard, nsmul_eq_mul]

theorem row_bound {M : CMatrix (Words (k+1) R)} (h : Tests 1 Finset.univ M)
    {b : ℝ} (hb : ∀ f : Fin (k+1) ↪o Fin s, weight (lift c ι (f.trans e) M v) ≤ b) :
    weight (lift c ι e (1 - rowCut R s k) v) ≤ s.choose (k+1) * b :=
  subset_sum_bound c ι e v h (complement_test rows_test)
    (fun g => complement_perm (rowCut_perm R s k g)) (outside_rows R s k) hb

theorem col_bound {M : CMatrix (Words (k+1) R)} (h : Tests (-1) Finset.univ M)
    {b : ℝ} (hb : ∀ f : Fin (k+1) ↪o Fin s, weight (lift c ι (f.trans e) M v) ≤ b) :
    weight (lift c ι e (1 - colCut R s k) v) ≤ s.choose (k+1) * b :=
  subset_sum_bound c ι e v h (complement_test cols_test)
    (fun g => complement_perm (columns_perm g)) (outside_cols R s k) hb

end

end QuantumSwitch.Paper.Lower.Environment
