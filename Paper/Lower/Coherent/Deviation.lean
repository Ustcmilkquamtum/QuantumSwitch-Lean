import Paper.Lower.Coherent.Product

/-!
# Hook-content deviation and control of the mass before coherent summation
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] (m n k : ℕ)

/-- The tensor product expansion gives the exact two-list constant. -/
theorem deviation :
    ‖(G R m n - 1) * P R m n k‖ ≤
      2 * ((k : ℝ) / Fintype.card R) + ((k : ℝ) / Fintype.card R)^2 := by
  let x := (k : ℝ) / Fintype.card R
  let δ := 2*x + x^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hd : 0 ≤ δ := by unfold δ; positivity
  have h₁ : (1 - δ) • P R m n k ≤ G R m n * P R m n k := by
    by_cases he : x ≤ 1
    · refine le_trans ?_ (product_lo R m n k he)
      exact smul_le_smul_of_nonneg_right (show 1 - δ ≤ (1 - x)^2 by
        unfold δ; nlinarith only [sq_nonneg x]) (P_pos _ _ _ _)
    · refine le_trans ?_ (product_pos R m n k)
      have hh : 1 - δ ≤ 0 := by unfold δ; nlinarith only [he,sq_nonneg x]
      exact smul_nonpos_of_nonpos_of_nonneg hh (P_pos _ _ _ _)
  have h₂ : G R m n * P R m n k ≤ (1 + δ) • P R m n k := by
    rw [show 1 + δ = (1 + x)^2 by unfold δ; ring]
    exact product_hi R m n k
  apply norm_interval
  · have hp := (product_pos R m n k).posSemidef.isHermitian
    rw [Matrix.sub_mul,Matrix.one_mul]
    exact hp.sub (P_pos R m n k).posSemidef.isHermitian
  · have hl : (-δ) • (1 : CMatrix (Input R m n)) ≤ (-δ) • P R m n k := by
      rw [neg_smul,neg_smul]
      exact neg_le_neg (smul_le_smul_of_nonneg_left (P_le _ _ _ _) hd)
    refine hl.trans ?_
    rw [Matrix.sub_mul,Matrix.one_mul,le_sub_iff_add_le,neg_smul,add_comm,← sub_eq_add_neg]
    rwa [sub_smul,one_smul] at h₁
  · refine le_trans ?_ (smul_le_smul_of_nonneg_left (P_le R m n k) hd)
    rw [Matrix.sub_mul,Matrix.one_mul,sub_le_iff_le_add,add_comm _ (P R m n k)]
    rwa [add_smul,one_smul] at h₂

theorem floor (hk : (k : ℝ) / Fintype.card R ≤ 1/2) :
    (1/4 : ℝ) • P R m n k ≤ G R m n := by
  refine le_trans ?_ ((product_lo R m n k (by linarith)).trans (product_le R m n k))
  refine smul_le_smul_of_nonneg_right ?_ (P_pos _ _ _ _)
  nlinarith only [hk, sq_nonneg ((k : ℝ) / Fintype.card R - 1/2)]

end

end QuantumSwitch.Paper.Lower.Coherent
