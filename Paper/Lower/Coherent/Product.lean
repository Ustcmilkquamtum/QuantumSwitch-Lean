import Paper.Lower.Coherent.Order

/-!
# Products of the two vacancy insertion operators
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

variable (R : Type) [Fintype R] [DecidableEq R] (m n k : ℕ)

/-- The variables m and n count the occupied records, excluding one vacancy
on each list. -/
abbrev Input := Domain R m × Domain R n
abbrev Output := codomain R m × codomain R n

def insertions : Matrix (Output R m n) (Input R m n) ℂ := assembly R m ⊗ₖ assembly R n
def P : CMatrix (Input R m n) := window R m k ⊗ₖ window R n k
def G : CMatrix (Input R m n) := (insertions R m n)ᴴ * insertions R m n

theorem gram_eq : G R m n = Bell.gram R m ⊗ₖ Bell.gram R n := by
  rw [G,insertions,conjTranspose_kronecker,← mul_kronecker_mul]
  rfl

theorem P_adjoint : (P R m n k)ᴴ = P R m n k := by
  rw [P,conjTranspose_kronecker,window_adjoint,window_adjoint]

theorem P_square : P R m n k * P R m n k = P R m n k := by
  rw [P,← mul_kronecker_mul,window_square,window_square]

theorem P_pos : 0 ≤ P R m n k :=
  (window_pos.posSemidef.kronecker window_pos.posSemidef).nonneg

theorem P_le : P R m n k ≤ 1 := by
  have h := tensor_mono (window_pos (R := R) (m := m)) (window_pos (R := R) (m := n))
    (window_le k) (window_le k)
  rwa [one_kronecker_one] at h

theorem G_pos : 0 ≤ G R m n := (posSemidef_conjTranspose_mul_self _).nonneg

variable [Nonempty R]

theorem reduces : Commute (G R m n) (P R m n k) := by
  unfold Commute SemiconjBy
  rw [gram_eq,P,← mul_kronecker_mul,← mul_kronecker_mul,
    (window_reduces k).eq,(window_reduces k).eq]

theorem product_pos : 0 ≤ G R m n * P R m n k := by
  rw [gram_eq,P,← mul_kronecker_mul]
  exact (window_gram_pos.posSemidef.kronecker window_gram_pos.posSemidef).nonneg

theorem product_lo (hk : (k : ℝ) / Fintype.card R ≤ 1) :
    (1 - (k : ℝ) / Fintype.card R)^2 • P R m n k ≤ G R m n * P R m n k := by
  rw [gram_eq,P,← mul_kronecker_mul,← tensor_squares]
  exact tensor_mono (smul_nonneg (sub_nonneg.mpr hk) window_pos)
    (smul_nonneg (sub_nonneg.mpr hk) window_pos) window_gram_lo window_gram_lo

theorem product_hi :
    G R m n * P R m n k ≤ (1 + (k : ℝ) / Fintype.card R)^2 • P R m n k := by
  rw [gram_eq,P,← mul_kronecker_mul,← tensor_squares]
  exact tensor_mono window_gram_pos window_gram_pos window_gram_hi window_gram_hi

theorem product_le : G R m n * P R m n k ≤ G R m n :=
  compress_le _ _ (P_adjoint R m n k) (P_square R m n k) (reduces R m n k)

variable {m n} {q : ℕ}

theorem assembly_le (hm : m ≤ q) :
    Bell.gram R m ≤ (1 + (q : ℝ) / Fintype.card R) • (1 : CMatrix _) := by
  refine gram_le.trans ?_
  exact smul_le_smul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hm) (by positivity)) _) zero_le_one

theorem global_bound (hm : m ≤ q) (hn : n ≤ q) :
    ‖G R m n‖ ≤ (1 + (q : ℝ) / Fintype.card R)^2 := by
  apply norm_of_pos_le (G_pos _ _ _).posSemidef (by positivity)
  have h := tensor_mono (posSemidef_conjTranspose_mul_self _).nonneg
    (posSemidef_conjTranspose_mul_self _).nonneg (assembly_le R hm) (assembly_le R hn)
  rw [tensor_squares,one_kronecker_one] at h
  rw [gram_eq]
  exact h

end

end QuantumSwitch.Paper.Lower.Coherent
